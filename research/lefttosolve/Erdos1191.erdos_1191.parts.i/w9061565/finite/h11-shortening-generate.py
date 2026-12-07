"""Regenerate the self-contained Lean certificate from the pinned ruler and CSV."""
import csv
from hashlib import sha256
from pathlib import Path

root = Path(__file__).resolve().parent
data = (root / "h11.txt").read_bytes()
certificate = (root / "h11-shortening.csv").read_bytes()
if sha256(data).hexdigest() != "5f9dc1165c267d37af171e953e72d6cfe121e5b4c31bbfbc9966f96600a850cd":
    raise ValueError("wrong H11 witness")
if sha256(certificate).hexdigest() != "5a751c02c3d9534f786d6d09723084cec6e1a205133b1eaeea9072c33779ac25":
    raise ValueError("wrong collision CSV")
marks = list(map(int, data.splitlines()))
rows = [[] for _ in range(9)]
for row in csv.DictReader(certificate.decode().splitlines()):
    t, s, i, j, u, v = map(int, row.values())
    if s != len(rows[t]) + 1:
        raise ValueError("unordered certificate")
    rows[t].append((i, j, u, v))

prefix = """import Mathlib

/-!
The 2,049 natural marks encode every decimal line of the H11 witness, SHA-256
5f9dc1165c267d37af171e953e72d6cfe121e5b4c31bbfbc9966f96600a850cd.
Collision rows encode CSV SHA-256
5a751c02c3d9534f786d6d09723084cec6e1a205133b1eaeea9072c33779ac25.
The numerical theorems below are proved by kernel reduction.
-/

namespace H11Obstruction

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
"""
lines = [prefix]
for block, start in enumerate(range(0, len(marks), 32)):
    chunk = ", ".join(map(str, marks[start:start+32]))
    lines.append(f"private def block{block} : Array ℕ := #[{chunk}]")

def selection(lo, hi):
    if hi - lo == 1:
        return f"(block{lo}).getD (i % 32) 0"
    mid = (lo + hi) // 2
    return f"(if i < {32*mid} then {selection(lo, mid)} else {selection(mid, hi)})"

lines.extend(["", "/-- Lookup in the complete zero-based mark table; only indices below 2049 are used. -/",
              "def mark (i : ℕ) : ℕ :=", "  if i < 2049 then " + selection(0, 65) + " else 0", ""])
lines.append("""def shifted (t s k : ℕ) : ℕ := if k < t then mark k else mark k - s

structure Row where
  i : ℕ
  j : ℕ
  u : ℕ
  v : ℕ

/-- The positive difference of (i,j) collides with that of (u,v).
The last two assertions check the distinct unordered *summands* directly. -/
def Collision (t s : ℕ) (r : Row) : Prop :=
  let a := shifted t s r.j
  let b := shifted t s r.u
  let c := shifted t s r.v
  let d := shifted t s r.i
  r.i < t ∧ t ≤ r.j ∧ r.j < 2049 ∧
    r.u < r.v ∧ r.v < 2049 ∧ (r.v < t ∨ t ≤ r.u) ∧
    a + b = c + d ∧ ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c))

instance (t s : ℕ) (r : Row) : Decidable (Collision t s r) := by
  unfold Collision
  infer_instance

private def verified (t : ℕ) : ℕ → List Row → Bool
  | _, [] => true
  | s, r :: rs => decide (Collision t s r) && verified t (s + 1) rs

private theorem atOffset {t : ℕ} (rs : List Row) (start offset : ℕ)
    (hv : verified t start rs = true) (hk : offset < rs.length) :
    ∃ w, Collision t (start + offset) w := by
  induction rs generalizing start offset with
  | nil => simp at hk
  | cons r rs ih =>
      have hc : Collision t start r := by
        by_contra h
        simp [verified, h] at hv
      have ht : verified t (start + 1) rs = true := by
        simpa [verified, hc] using hv
      cases offset with
      | zero => exact ⟨r, by simpa using hc⟩
      | succ k =>
        have hk' : k < rs.length := by simpa using hk
        obtain ⟨w, hw⟩ := ih (start + 1) k ht hk'
        have he : (start + 1) + k = start + (k + 1) := by omega
        rw [he] at hw
        exact ⟨w, hw⟩
""")
for t in range(1, 9):
    witnesses = ",\n  ".join("⟨" + ", ".join(map(str, r)) + "⟩" for r in rows[t])
    lines.append(f"private def rows{t} : List Row := [{witnesses}]")
    lines.append(f"""private theorem ok{t} :
    verified {t} 1 rows{t} = true ∧
      rows{t}.length + 1 = mark {t} - mark ({t} - 1) := by decide
""")
lines.append("private def rows : ℕ → List Row")
lines.extend(f"  | {i} => rows{i}" for i in range(1, 9))
lines.append("  | _ => []")
lines.append("""
private theorem covers (t : ℕ) (ht : 1 ≤ t) (h8 : t ≤ 8) :
    verified t 1 (rows t) = true ∧ (rows t).length + 1 = mark t - mark (t - 1) := by
  interval_cases t <;> first
    | exact ok1
    | exact ok2
    | exact ok3
    | exact ok4
    | exact ok5
    | exact ok6
    | exact ok7
    | exact ok8

/-- Every order-preserving positive translation capable of lowering the
mark at index eight gives two different unordered pairs with equal sums. -/
theorem all_shifts_have_collision (t s : ℕ) (ht : 1 ≤ t) (h8 : t ≤ 8)
    (hs : 0 < s) (hgap : s < mark t - mark (t - 1)) : ∃ w, Collision t s w := by
  obtain ⟨hv, hl⟩ := covers t ht h8
  have hk : s - 1 < (rows t).length := by omega
  obtain ⟨w, hw⟩ := atOffset (rows t) 1 (s - 1) hv hk
  have he : 1 + (s - 1) = s := by omega
  rw [he] at hw
  exact ⟨w, hw⟩

theorem binding_rank : mark 8 = 298 ∧ 128 * mark 8 = 149 * (4 * 4^3) := by decide

theorem bounds_at_all_scales (k : Fin 12) :
    128 * mark (2^k.val) ≤ 149 * ((k.val + 1) * 4^k.val) := by
  fin_cases k <;> decide

theorem unique_binding_scale (k : Fin 12) :
    128 * mark (2^k.val) = 149 * ((k.val + 1) * 4^k.val) ↔ k.val = 3 := by
  fin_cases k <;> decide

/-- No positive-gap operation on a nonempty suffix can preserve the order,
lower the binding mark and retain uniqueness of unordered pair sums. -/
theorem ordered_improvement_has_collision (t s : ℕ) (ht : 1 ≤ t)
    (horder : ∀ k, 1 ≤ k → k < 2049 → shifted t s (k - 1) < shifted t s k)
    (hlower : shifted t s 8 < mark 8) : ∃ w, Collision t s w := by
  have h8 : t ≤ 8 := by
    by_contra! h
    simp [shifted, h] at hlower
  have hs : 0 < s := by
    by_contra! h
    have hz : s = 0 := by omega
    subst s
    simp [shifted] at hlower
  have ha := horder t ht (by omega)
  have hp : t - 1 < t := by omega
  simp [shifted, hp] at ha
  exact all_shifts_have_collision t s ht h8 hs (by omega)

end H11Obstruction
""")
(root / "H11Obstruction.lean").write_text("\n".join(lines))
