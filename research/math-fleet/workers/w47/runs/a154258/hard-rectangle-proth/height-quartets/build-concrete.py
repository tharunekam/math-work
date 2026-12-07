"""Emit reproducible Lean certificates for least-index witnesses in the five quartets."""
import json
from pathlib import Path

root = Path(__file__).resolve().parent
target = root / "concrete"
target.mkdir(exist_ok=True)
fib = [0, 1]
while len(fib) <= 144:
    fib.append(fib[-1] + fib[-2])

def header(module, dep):
    return f"""module
prelude
public import {dep}
@[expose] public section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace SunA154258.QuartetConcrete.{module}
open SunA154258.HardRectangle

"""

def emit_prime(row):
    k = row["k"]
    p, odd = int(row["p"]), int(row["odd_multiplier"])
    e = row["exponent"]
    z = pow(int(row["proth_base"]), odd, p)
    assert p == odd * (1 << e) + 1 and p < ((1 << e) + 1)**2
    assert pow(z, 1 << (e-1), p) == p-1
    name = f"Q{k}Prime"
    source = header(name, "RectangleArithmetic") + f"""def p : Nat := {p}
def z : Nat := {z}
theorem repeated_squaring : squares p z {e-1} = p-1 := by decide +kernel
theorem size_bound : p < (2^{e}+1)^2 := by decide +kernel
theorem prime_shape : 2≤p ∧ p%2=1 := by decide +kernel
#print axioms repeated_squaring
end SunA154258.QuartetConcrete.{name}
"""
    (target/(name+".lean")).write_text(source)

def checked_row(row, n, s, count):
    divisors = []
    for t in range(2, count+2):
        residual = n - fib[s] - fib[t]**2
        if fib[s]%2 == 0 and fib[t]%2 == 0:
            d = 0
        elif residual%2 == 0:
            d = 2
        else:
            d = next(p for p, _, _ in row["cover"] if residual % p == 0)
        assert d == 0 or 1 < d < residual
        divisors.append(d)
    data = ",".join(map(str, divisors))
    return f"""private def row_{s} : List Nat := [{data}]
private theorem verified_{s} (t : Fin {count}) : ∃ d, covered n {s} (t.val+2) d = true := by
  have h : checkRow n {s} 2 row_{s} = true := by decide +kernel
  have len : row_{s}.length = {count} := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n {s} row_{s} 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

"""

def emit_box(row, j, height):
    k = row["k"]
    name = f"Q{k}Offset{j}"
    n = int(row["first_input"]) + j
    s, t = (2*k-2, k-2) if j == 0 else (j+1, k)
    assert n == int(row["p"]) + fib[s] + fib[t]**2
    count = height-2
    source = header(name, f"Q{k}Prime") + f"""def n : Nat := {n}
theorem winning_shift : n = SunA154258.QuartetConcrete.Q{k}Prime.p + (fastFib {s} + fastFib {t} * fastFib {t}) := by decide +kernel

"""
    source += "".join(checked_row(row, n, s, count) for s in range(2, count+2))
    source += f"""theorem finite_cover (s t : Fin {count}) : ∃ d, covered n (s.val+2) (t.val+2) d = true := by
  obtain ⟨v,hv⟩ := s
  match v, hv with
"""
    source += "".join(f"  | {i}, _ => exact verified_{i+2} t\n" for i in range(count))
    source += f"  | v + {count}, h => omega\n\n#print axioms finite_cover\nend SunA154258.QuartetConcrete.{name}\n"
    (target/(name+".lean")).write_text(source)

for row in json.loads((root/"certificates.json").read_text()):
    emit_prime(row)
    for j, h in enumerate(row["least_max_indices"]):
        emit_box(row, j, h)
    print(row["k"], "four boxes generated", flush=True)
