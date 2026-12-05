"""Compile the self-contained supplier modules with the pinned Lean kernel."""
from hashlib import sha256
from pathlib import Path
import json
import re
import subprocess
import sys

MODULES = {
    "CunninghamSupplierDivisors": ["minus_divisor", "plus_divisor", "alternative_link", "alternative_least"],
    "ForcedSupplierArithmetic": ["twins", "cutoff", "excluded_links", "gap_comparisons"],
    "CunninghamSupplierFactors": ["power_quotient", "terminal_exponent", "first_predecessor",
                                 "chain_predecessor", "square_power_quotient"],
    "SupplierResidue1260": ["finite_sieve","residue"],
    "ThreePowerSupplierArithmetic": ["odd_part_factor","eleven_table","eleven_period","small_obstructions"],
    "DyadicSubtreeCount": ["proper_divisor_gap","gap_bound","count_above_threshold","fine_count"],
    "SecondTerminalGap": ["fine_gap","coarse_gap","fine_exponent","coarse_exponent"],
    "SquarefreeSupplierCaps": ["tail_product","cap31","cap127","exclude_sixteen","exclude_without_thirteen","exclude_without_103","exclude_after_103","separated_tail","exponent_thirteen_tail"],
    "SquarefreeSupplierCycle": ["squarefree_obstruction"],
    "UnarySupplierPath": ["cancel","mersenne_bits","doubled_prefix","offsets_lt_scale","path_lower"],
    "ShortSupplierDivisor": ["common_divisor","at_binary_rank"],
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def main():
    source, output = map(Path, sys.argv[1:])
    output.mkdir(parents=True, exist_ok=True)
    version = subprocess.check_output(["lean", "--version"], text=True)
    (output / "version.txt").write_text(version)
    if "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
        raise RuntimeError(version)
    results = {}
    for module, declarations in MODULES.items():
        original = (source / (module + ".lean")).read_bytes()
        names = [module + "." + name for name in declarations]
        probe = output / (module + ".lean")
        probe.write_bytes(original + b"\n" +
                          "".join("#print axioms " + name + "\n" for name in names).encode())
        run = subprocess.run(["lean", "-j1", "-DwarningAsError=true", probe.name], cwd=output,
                             text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (output / (module + ".log")).write_text(run.stdout)
        reports = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", run.stdout)
        parsed = {name: [a.strip() for a in axioms.split(",") if a.strip()]
                  for name, axioms in reports}
        clean = (run.returncode == 0 and len(reports) == len(names) and set(parsed) == set(names)
                 and len(run.stdout.strip().splitlines()) == len(names)
                 and all(set(values) <= ALLOWED for values in parsed.values()))
        results[module] = {"sha256": sha256(original).hexdigest(), "returncode": run.returncode,
                           "axioms": parsed, "clean": clean}
        print(module, run.stdout, flush=True)
    (output / "results.json").write_text(json.dumps(results, indent=2) + "\n")
    return 0 if all(item["clean"] for item in results.values()) else 1

if __name__ == "__main__":
    sys.exit(main())
