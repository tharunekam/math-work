"""Generate kernel-checked Lean certificate rows from the independently stored Gaussian witnesses."""
from pathlib import Path
import json

base = Path(__file__).parent
rows = json.loads((base / "a101406-gaussian-witnesses.json").read_text())
assert [row["n"] for row in rows] == list(range(1, 101))
chunks = []
for row in rows:
    n, k = row["n"], row["k"]
    x = k ** n
    exponent_bits = (x // k).bit_length()
    chunks.append(f"""set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_{n} : ∃ k : ℕ, (k ^ {n} * (k ^ {n} - 1) - 1).Prime :=
  rowFromCheck {k} {n} {k.bit_length()} {exponent_bits} ({row["re"]}, {row["im"]})
    (by norm_num) (by decide +kernel)

""")
chunks.append("""set_option maxHeartbeats 10000000 in
theorem certified_range (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 100) :
    ∃ k : ℕ, (k ^ n * (k ^ n - 1) - 1).Prime := by
  interval_cases n
""")
chunks.extend(f"  · exact row_{n}\n" for n in range(1, 101))
chunks.append("\nend A101406\n")
(base / "Rows.lean").write_text("".join(chunks))
