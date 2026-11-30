#!/usr/bin/env python3
"""Check the output of `lake env lean scripts/AxiomsAudit.lean`.

Usage: check_axioms.py LOG AUDIT_SOURCE

Every declaration named on a `#print axioms` line of AUDIT_SOURCE must appear in the log, and each may
depend only on `propext`, `Classical.choice` and `Quot.sound`. Lean wraps long axiom lists over several
lines, so the whole log is parsed.
"""
import re
import sys


def main() -> int:
    if len(sys.argv) != 3:
        print(__doc__)
        return 2
    log = open(sys.argv[1], encoding="utf-8").read()
    source = open(sys.argv[2], encoding="utf-8").read()
    expected = re.findall(r"^#print axioms\s+(\S+)", source, re.MULTILINE)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    found = {}
    for m in re.finditer(r"'(\S+?)' depends on axioms: \[([^\]]*)\]", log):
        found[m.group(1)] = {a.strip() for a in m.group(2).split(",") if a.strip()}
    for m in re.finditer(r"'(\S+?)' does not depend on any axioms", log):
        found[m.group(1)] = set()
    failed = not expected
    for name in expected:
        if name not in found:
            print(f"FAIL {name}: no axiom report")
            failed = True
        elif not found[name] <= allowed:
            print(f"FAIL {name}: unexpected axioms {sorted(found[name] - allowed)}")
            failed = True
    if re.search(r"^.*error:", log, re.MULTILINE):
        print("FAIL: the audit file reported an error")
        failed = True
    print(f"{len(expected)} declarations audited; "
          f"{'FAILED' if failed else 'all depend only on propext, Classical.choice, Quot.sound'}")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
