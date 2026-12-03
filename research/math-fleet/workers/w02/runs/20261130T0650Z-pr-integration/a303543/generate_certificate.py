#!/usr/bin/env python3
"""Generate the registered finite Catalan-plus-two-squares certificate.

The Lean proof verifies each equation and positive Catalan-index condition.
This covers n <= 300 only and does not use the unrestricted parent statement.
"""
from hashlib import sha256
from math import comb, isqrt
from pathlib import Path
import json


def main():
    here = Path(__file__).resolve().parent
    catalans = {k: comb(2*k, k) // (k+1) for k in range(1, 7)}
    pairs = sorted(((k, m) for k in catalans for m in catalans if k <= m),
                   key=lambda km: (max(km), sum(km), km))
    witnesses = []
    for n in range(2, 301):
        found = None
        for k, m in pairs:
            rest = n - catalans[k] - catalans[m]
            if rest < 0:
                continue
            for a in range(isqrt(rest) + 1):
                b = isqrt(rest - a*a)
                if a*a + b*b == rest:
                    found = {"n": n, "a": a, "b": b, "k": k, "m": m}
                    break
            if found is not None:
                break
        if found is None:
            raise ValueError(f"No witness for {n}")
        witnesses.append(found)
    used = sorted({r[key] for r in witnesses for key in ("k", "m")})
    values = {1: "catalan_one", 2: "catalan_two", 3: "catalan_three"}
    lines = [
        "import OMAReductions.R_oeis_a303543_R1",
        "import Mathlib",
        "",
        "-- Agent: ChatGPT",
        "-- Model: GPT-6 Astra Pro",
        "-- Exact finite leaf through 300; the unrestricted parent is not used.",
        "",
    ]
    for k in used:
        if k > 3:
            name = f"a303543_catalan_{k}"
            values[k] = name
            lines.extend([
                f"private theorem {name} : catalan {k} = {catalans[k]} :=",
                f"  (catalan_eq_centralBinom_div {k}).trans (by decide +kernel)",
                "",
            ])
    lines.extend([
        "theorem OMA.solution : OMA.R_oeis_a303543_R1.H1 := by",
        "  intro n hn",
        "  interval_cases n",
        "  · intro h; omega",
        "  · intro h; omega",
    ])
    for r in witnesses:
        a, b, k, m = (r[x] for x in ("a", "b", "k", "m"))
        assert k > 0 and m > 0
        assert a*a + b*b + catalans[k] + catalans[m] == r["n"]
        lemmas = ", ".join(dict.fromkeys((values[k], values[m])))
        lines.append(f"  · intro _; exact ⟨{a}, {b}, {k}, {m}, by norm_num [{lemmas}]⟩")
    lines.append("")
    raw = "\n".join(lines).encode()
    (here / "oeis-a303543.R1.H1.lean").write_bytes(raw)
    (here / "witnesses.json").write_text(json.dumps(witnesses, indent=2) + "\n")
    report = {
        "target": "oeis-a303543.R1.H1",
        "proof_path": "proofs/oeis-a303543.R1.H1.lean",
        "proof_bytes": len(raw), "proof_sha256": sha256(raw).hexdigest(),
        "substantive_cases": len(witnesses), "vacuous_cases": [0, 1],
        "used_catalan_indices": used,
        "catalan_values": {k: catalans[k] for k in used},
        "all_equations_and_positive_indices_checked": True,
        "lean_compiled": False, "official_checked": False,
        "unbounded_parent_proved": False,
    }
    (here / "GENERATION.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report))


if __name__ == "__main__":
    main()
