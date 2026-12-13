"""Build the A234567 counterexample and check its declared trust boundary."""
import argparse
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parent
ordinary = {"series_identity", "identifies", "phi_eq", "fermat", "counterexample_of_check"}
numerical = {"verified", "no_witness_even_with_floor", "counterexample", "refutation"}
standard = {"propext", "Classical.choice", "Quot.sound"}


def run(*args, capture=False):
    print("+", *args, flush=True)
    result = subprocess.run(args, cwd=root, text=True, encoding="utf-8", errors="replace",
                            stdout=subprocess.PIPE if capture else None,
                            stderr=subprocess.STDOUT)
    if result.returncode:
        if capture:
            print(result.stdout, file=sys.stderr)
        raise SystemExit(result.returncode)
    return result.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch", action="store_true", help="get the pinned Mathlib cache first")
    if parser.parse_args().fetch:
        imports = {m for p in (root / "Proof").glob("*.lean")
                   for m in re.findall(r"^(?:public )?import (Mathlib\.\S+)$",
                                       p.read_text("utf-8"), re.M)}
        run("lake", "exe", "cache", "get", *sorted(imports))
    run("lake", "build")
    log = run("lake", "env", "lean", "-DwarningAsError=true", "Proof/Main.lean", capture=True)
    print(log)
    reports = dict(re.findall(r"'StrictCheck\.(\w+)' depends on axioms:\s*\[([^\]]*)\]", log))
    if set(reports) != ordinary | numerical:
        raise SystemExit("Incomplete axiom report")
    extras = {name: {ax.strip() for ax in raw.split(",")} - standard
              for name, raw in reports.items()}
    if any(extras[name] for name in ordinary):
        raise SystemExit("Additional dependency in the mathematical proof")
    cert = extras["verified"]
    if (len(cert) != 1 or not re.fullmatch(r"(?:_private\.Proof\.Finite\.0\.)?(?:StrictCheck\.)?verified\._native\.native_decide\.ax_\d+_\d+",
                                            next(iter(cert)))):
        raise SystemExit("Expected one native_decide dependency for the finite computation")
    if any(extras[name] != cert for name in numerical):
        raise SystemExit("Inconsistent numerical dependencies")
    print("PASS. Five ordinary proofs and four results using one shared native computation.")


if __name__ == "__main__":
    main()
