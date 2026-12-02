"""Assemble the checked source modules into one portable Lean certificate."""

from pathlib import Path

ROOT = Path(__file__).resolve().parent
ORDER = [
    "Common", "Squarefree", "Divisibility", "PrimeSupport", "Semiprime",
    "KnownCounterexample", "Conclusions",
]
HEADER = """/-!
# OEIS A070251: source conjectures about unrelated factorial numbers

Primary sources: https://oeis.org/A070251 and https://oeis.org/A055932
Credit for the new positive certificates: @tharunekam, assisted by ChatGPT.
Delegated proof development and independent review used gpt-6.2-astra workers.

The powerful-value counterexample at n = 35 was already published by @rexmhall09
in https://github.com/lefttosolve2/open-math-agents/pull/30401. It is included
with its existing credit; no novelty is claimed for that negative result.

This file proves the four precise positive conjecture groups in the entry:
squarefree values, composite divisibility, prime support, and twice-prime inputs.
The informal word 'often' about A025487 specifies no quantitative proposition
and is not asserted to be an asymptotic theorem here.

Pinned toolchain: Lean 4.33.1; mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
All statements are unconditional; no original conjecture theorem is assumed.
-/
"""


def main() -> None:
    imports, bodies = [], []
    for name in ORDER:
        body = []
        for line in (ROOT / f"{name}.lean").read_text().splitlines():
            if line.startswith("import "):
                if line.startswith("import Mathlib") and line not in imports:
                    imports.append(line)
            else:
                body.append(line)
        bodies.append("\n".join(body).strip())
    result = "\n".join(imports) + "\n\n" + HEADER + "\n" + "\n\n".join(bodies) + "\n"
    (ROOT / "A070251.lean").write_text(result)
    print(f"Combined certificate: {len(result.encode())} bytes")


if __name__ == "__main__":
    main()
