"""Reproduce the archived NETCONF baseline. Python 3.10+ and Lean 4.19.0."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

CASE = Path(__file__).resolve().parent / "cases" / "netconf"
MANIFEST = "4770911b1d1baa340e19c6cfddd6bfd0bd8f0b89f980e000f137dc0ea29b6ebb"
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def require(condition, message):
    if not condition:
        raise SystemExit(f"FAIL: {message}")


def check_snapshot(root):
    manifest = (root / "SHA256SUMS").read_bytes()
    require(sha256(manifest).hexdigest() == MANIFEST, "unexpected input manifest")
    names = set()
    for line in manifest.decode("ascii").splitlines():
        expected, name = line.split("  ", 1)
        path = root / name
        require(path.is_file() and sha256(path.read_bytes()).hexdigest() == expected,
                f"missing or modified snapshot file {name}")
        names.add(name)
    lean = {p.relative_to(root).as_posix() for p in root.rglob("*.lean") if ".lake" not in p.parts}
    require(lean == {n for n in names if n.endswith(".lean")}, "unexpected Lean source list")
    print(f"{len(names)} pinned files match the archived baseline.", flush=True)


def run(*args):
    print("+", *args, flush=True)
    res = subprocess.run(args, cwd=CASE, encoding="utf-8", errors="replace",
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if res.returncode or re.search(r"(?im)^(?:PANIC|error:|uncaught exception|warning:)", res.stdout):
        print(res.stdout)
        raise SystemExit(res.returncode or 1)
    return res.stdout


def check_axioms(output):
    source = (CASE / "Audit.lean").read_text(encoding="utf-8")
    names = re.findall(r"^#print axioms (\S+)$", source, re.M)
    results = re.findall(
        r"'([^']+)'\s+(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
        output,
    )
    require(len(names) == len(set(names)) == 131, "wrong number of audited names")
    require(Counter(n for n, _ in results) == Counter(names), "missing or duplicate axiom reports")
    deps = {a.strip() for _, group in results for a in group.split(",") if a.strip()}
    require(deps <= ALLOWED, f"unexpected axiom dependencies {sorted(deps - ALLOWED)}")
    print(f"{len(names)} named theorems audited. Dependencies: {', '.join(sorted(deps))}")


def check_traces(output):
    expected = (CASE / "evidence" / "traces.txt").read_text(encoding="utf-8")
    require(output == expected, "trace output differs from the archived run")
    count = len(re.findall(r"^\[", output, re.M))
    require(count == 26, "unexpected trace count")
    print(output.splitlines()[1])
    print(f"{count} recorded traces reproduced, including the two search witnesses.")


def main():
    check_snapshot(CASE)
    version = run("lake", "env", "lean", "--version")
    require("version 4.19.0," in version, f"expected Lean 4.19.0, got {version.strip()}")
    run("lake", "build", "netconf")
    check_axioms(run("lake", "env", "lean", "-t0", "Audit.lean"))
    replay = run("lake", "env", "lean", "--run", "Replay.lean")
    require("Kernel replay OK. 555 theorem declarations including generated ones. "
            "No new logical axioms." in replay, "incomplete kernel replay")
    print(replay.strip().splitlines()[-1])
    check_traces(run("lake", "exe", "netconf", "all"))
    print("PASS: NETCONF baseline reproduced. Agent independence remains unassessed.")


if __name__ == "__main__":
    sys.stdout.reconfigure(errors="backslashreplace")
    main()
