#!/usr/bin/env python3
"""Build standalone Lean certificates for totients of binomial coefficients.

All Python calculations propose data; the Lean kernel must check the output.
No catalog problem, conjecture, or witness search is encoded in this utility.
"""
import argparse
from collections import Counter
import hashlib
import importlib.util
import json
import math
from pathlib import Path

TOOLS = Path(__file__).resolve().parent.parent


def module(name, relative):
    spec = importlib.util.spec_from_file_location(name, TOOLS / relative)
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


def binomial_factors(n, k, factor):
    if type(n) is not int or type(k) is not int or not 0 <= k <= n <= 10**12:
        raise ValueError("Expected 0 <= K <= N <= 10^12")
    width = min(k, n - k)
    if k > 100:
        raise ValueError("This tool limits the lower binomial argument K to 100")
    counts = Counter()
    for value in range(n - width + 1, n + 1):
        counts.update(dict(factor(value)))
    for value in range(2, width + 1):
        counts.subtract(dict(factor(value)))
    if any(exponent < 0 for exponent in counts.values()):
        raise ValueError("Nonintegral factorization")
    factors = [[p, e] for p, e in sorted(counts.items()) if e]
    value = math.comb(n, k)
    if math.prod(p**e for p, e in factors) != value:
        raise ValueError("Factorization disagrees with independently computed binomial coefficient")
    phi = math.prod(p**(e-1)*(p-1) for p, e in factors)
    return {"n": n, "k": k, "value": value, "factors": factors, "totient": phi}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("values", type=int, nargs="+", metavar="N_OR_K")
    parser.add_argument("--output-dir", type=Path, required=True)
    args = parser.parse_args()
    if len(args.values) % 2 or len(args.values) > 32:
        parser.error("Supply between one and sixteen N K pairs")
    pairs = list(dict.fromkeys(zip(args.values[::2], args.values[1::2])))
    prime = module("certificate_primes", "prime-certificate/generate.py")
    binomial = module("certificate_binomials", "binomial-certificate/generate.py")
    totient = module("certificate_totients", "totient-certificate/generate.py")
    records = [binomial_factors(n, k, prime.factor) for n, k in pairs]
    primes = sorted({p for record in records for p, _ in record["factors"]})
    pieces = [prime.generate(primes), binomial.generate(pairs), totient.generate([
        {"name": f"factored_{r['n']}_{r['k']}", "factors": r["factors"]}
        for r in records], "LucasCertificate")]
    imports = ["import Mathlib"]
    bodies = []
    for piece in pieces:
        body = []
        for line in piece.splitlines():
            if line.startswith("import "):
                if line not in imports:
                    imports.append(line)
            else:
                body.append(line)
        bodies.append("\n".join(body).strip())
    end = ["namespace ArithmeticCertificate", ""]
    names = []
    for record in records:
        n, k, phi = record["n"], record["k"], record["totient"]
        name = f"totient_choose_{n}_{k}"
        names.append(name)
        end.extend([
            f"theorem {name} : Nat.totient (Nat.choose {n} {k}) = {phi} :=",
            f"  (congrArg Nat.totient BinomialCertificate.choose_{n}_{k}).trans",
            f"    TotientCertificate.factored_{n}_{k}", ""])
    end.append("end ArithmeticCertificate")
    source = "\n".join(imports) + "\n\n" + "\n\n".join(bodies) + "\n\n" + "\n".join(end) + "\n"
    if len(source.encode()) > 500000:
        raise ValueError("Generated arithmetic proof exceeds the conservative byte limit")
    audit = source + "\n" + "\n".join("#print axioms _root_.ArithmeticCertificate." + n for n in names) + "\n"
    args.output_dir.mkdir(parents=True, exist_ok=False)
    (args.output_dir / "Arithmetic.lean").write_text(source)
    (args.output_dir / "Audit.lean").write_text(audit)
    (args.output_dir / "input.json").write_text(json.dumps(records, indent=2) + "\n")
    manifest = {"scope": "Proposed generic arithmetic certificates; not checked by this generation command",
                "pairs": pairs, "source_sha256": hashlib.sha256(source.encode()).hexdigest(),
                "audit_sha256": hashlib.sha256(audit.encode()).hexdigest(), "bytes": len(source.encode()),
                "generator_hashes": {str(p.relative_to(TOOLS)): hashlib.sha256(p.read_bytes()).hexdigest() for p in [
                    Path(__file__), TOOLS / "prime-certificate/generate.py", TOOLS / "prime-certificate/LucasTemplate.lean",
                    TOOLS / "binomial-certificate/generate.py", TOOLS / "totient-certificate/generate.py"]}}
    (args.output_dir / "generation.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(json.dumps(manifest, indent=2))


if __name__ == "__main__":
    main()
