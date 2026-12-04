"""Check the eight prime cofactors at the preserved chunk-010 endpoint."""

from hashlib import sha256
import json
from math import gcd, prod
from pathlib import Path
import tarfile


HERE = Path(__file__).resolve()
CERTIFICATE = HERE.with_name("candidate_eight_pratt_certificate.json")
ARCHIVE = HERE.parent / "run_10e24_extension_64" / "chunk_010.tar.gz"
FOLLOWUP = HERE.with_name("candidate_followup_chunk010.json")
EXPECTED_ENDPOINT = 1000000000067669741059920
EXPECTED_SHIFTS = (1, 2, 3, 4, 6, 8, 12, 24)


def require(check, message):
    if not check:
        raise ValueError(message)


def checked_prime_nodes(nodes):
    """Every odd node has a complete p-1 factorization into earlier primes."""
    proved = {}
    edges = 0
    previous = 0
    for node in nodes:
        p = int(node["prime"])
        require(p > previous, "prime nodes must be strictly increasing")
        previous = p
        if p == 2:
            require(set(node) == {"prime"}, "base node")
            proved[p] = []
            continue
        require(p > 2 and p % 2 == 1, "candidate parity")
        generator = int(node["generator"])
        require(1 < generator < p, "generator range")
        factors = [(int(q), int(e)) for q, e in node["factorization_of_prime_minus_one"]]
        distinct = [q for q, _ in factors]
        require(distinct == sorted(set(distinct)), "repeated or unordered factors")
        require(all(q in proved and e >= 1 for q, e in factors), "uncertified factor")
        require(prod(q ** e for q, e in factors) == p - 1, "factor product")
        require(pow(generator, p - 1, p) == 1, "Fermat identity")
        for q in distinct:
            residue = pow(generator, (p - 1) // q, p)
            require(gcd(p, residue - 1) == 1, "Lucas order certificate")
        proved[p] = distinct
        edges += len(distinct)
    return proved, edges


def run():
    certificate_bytes = CERTIFICATE.read_bytes()
    archive_bytes = ARCHIVE.read_bytes()
    followup_bytes = FOLLOWUP.read_bytes()
    cert = json.loads(certificate_bytes)
    followup = json.loads(followup_bytes)
    require(cert["schema"] == "pratt-lucas-v1", "certificate schema")
    require(cert["archive_path"] == str(ARCHIVE.relative_to(HERE.parent)), "archive path")
    require(cert["archive_sha256"] == sha256(archive_bytes).hexdigest(), "archive hash")
    require(followup["archive_sha256"] == cert["archive_sha256"], "followup archive")
    require(cert["member"] == "remaining_candidates.json", "historical archive member")
    with tarfile.open(ARCHIVE, "r:gz") as arc:
        stated, = json.load(arc.extractfile(cert["member"]))
    n = int(cert["endpoint"])
    t = int(cert["multiplier"])
    require(n == int(stated["n"]) == int(followup["n"]) == EXPECTED_ENDPOINT, "endpoint")
    require(t == int(stated["t"]) == int(followup["t"]), "multiplier")
    require(n == 360360 * t and t % 2 == 0 and stated["branch"] == "even_t", "wheel branch")
    roots = {int(k): int(p) for k, p in cert["roots"].items()}
    historical = stated["exploratory_cofactor_tests"]
    require(tuple(sorted(roots)) == tuple(sorted(map(int, historical))) == EXPECTED_SHIFTS,
            "exact eight shifts")
    proved, edges = checked_prime_nodes(cert["nodes_in_increasing_order"])
    rows = []
    for k, p in sorted(roots.items()):
        require(p in proved, "missing prime certificate")
        require(int(historical[str(k)]["base"]) == k, "historical base")
        require(int(historical[str(k)]["cofactor"]) == p, "historical cofactor")
        require(k * p == n-k and gcd(k,p) == 1, "shift factorization")
        tau = 2 * sum(k % d == 0 for d in range(1, k+1))
        require(tau <= k+2, "actual divisor budget")
        rows.append({"shift": k, "certified_prime": str(p), "tau_n_minus_k": tau, "budget": k+2})
    reachable = set()
    stack = list(roots.values())
    while stack:
        p = stack.pop()
        if p not in reachable:
            reachable.add(p)
            stack.extend(proved[p])
    require(reachable == set(proved), "extraneous prime nodes")
    require(int(followup["shift"]) == 5, "historical rejection shift")
    extras = set(map(int, followup["distinct_positive_divisors"]))
    require(len(extras) > 7 and all(d > 0 and (n-5) % d == 0 for d in extras),
            "historical shift-5 divisor certificate")
    return {
        "result": "PASS",
        "certificate_sha256": sha256(certificate_bytes).hexdigest(),
        "verifier_sha256": sha256(HERE.read_bytes()).hexdigest(),
        "archive_sha256": cert["archive_sha256"],
        "followup_sha256": sha256(followup_bytes).hexdigest(),
        "endpoint": str(n), "multiplier": str(t),
        "prime_nodes_including_two": len(proved), "factor_edges": edges, "shifts": rows,
        "k5_distinct_verified_divisors": len(extras), "k5_budget": 7,
    }


if __name__ == "__main__":
    print(json.dumps(run(), indent=2, sort_keys=True))
