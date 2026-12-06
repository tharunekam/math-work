"""Write the exact public theorem contract for the aligned 109-cutoff kernel run."""
import json
from pathlib import Path
import sys

plan = json.loads(Path(sys.argv[1]).read_bytes())[-1]
expected = {
    "WeightedCover": ["leafOK_of_bucketOK", "blockedFromPrimes_of_leaf", "blockedFromPrimes_of_all_residues"],
    "Transport": ["blocked_of_transport"],
    "Alignment109": ["transfer_" + m["source"] + "_" + m["target"] for m in plan["translations"]],
    "Reflection109": ["coversFromPrimes_flip", "no_cover_of_even_profile"],
    "Witness109": ["integer_cover", "translated_residues", "period_eq_prime_product", "consecutive_units"],
    "Cases109": ["no_cover_from_primes"],
    "Exact109": ["cover_lower", "not_cover_upper", "cover_iff", "exact_on_interval"],
}
def namespace(module):
    if module in {"WeightedCover","Transport"}:
        return "Fleet687.Weighted."
    if module == "Alignment109":
        return "Fleet687.Alignment109."
    return "Fleet687.Exact109."
names = {module:[namespace(module) + name for name in entries] for module,entries in expected.items()}
assert sum(map(len,names.values())) == 26
Path(sys.argv[2]).write_text(json.dumps(names,indent=2)+"\n",encoding="utf-8")
