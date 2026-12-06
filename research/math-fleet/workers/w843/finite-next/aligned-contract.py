"""Write the exact public theorem contract for the affine-transport cutoff kernel run."""
import json
from pathlib import Path
import sys

plan = json.loads(Path(sys.argv[1]).read_bytes())
cutoff = plan["cutoff"]
expected = {
    "WeightedCover": ["leafOK_of_bucketOK", "blockedFromPrimes_of_leaf", "blockedFromPrimes_of_all_residues"],
    "Transport": ["blocked_of_transport"],
    f"Alignment{cutoff}": ["transfer_" + m["source"] + "_" + m["target"] for m in plan["translations"]],
    f"Reflection{cutoff}": ["coversFromPrimes_flip", "no_cover_of_even_profile"],
    f"Witness{cutoff}": ["integer_cover", "translated_residues", "period_eq_prime_product", "consecutive_units"],
    f"Cases{cutoff}": ["no_cover_from_primes"],
    f"Exact{cutoff}": ["cover_lower", "not_cover_upper", "cover_iff", "exact_on_interval"],
}
def namespace(module):
    if module in {"WeightedCover","Transport"}:
        return "Fleet687.Weighted."
    if module == f"Alignment{cutoff}":
        return f"Fleet687.Alignment{cutoff}."
    return f"Fleet687.Exact{cutoff}."
names = {module:[namespace(module) + name for name in entries] for module,entries in expected.items()}
assert sum(map(len,names.values())) == 15 + len(plan["translations"])
Path(sys.argv[2]).write_text(json.dumps(names,indent=2)+"\n",encoding="utf-8")
