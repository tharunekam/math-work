import NineteenLongChains

/-! Periodic costs for the prime-half paths at indices 3^j · 5^e. -/

namespace PowerFiveChainCounts

open NineteenLongChains (logs)

def cost (y : Nat) : Nat :=
  let s := logs y 5
  s.1 + s.2.1 + s.2.2

def advance : Nat → Nat → Nat
  | 0, y => y
  | n+1, y => advance n (y^5%19)

def total : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, y => cost y + total n (y^5%19)

theorem split_total (a b y : Nat) : total (b+a) y = total a y + total b (advance a y) := by
  induction a generalizing y with
  | zero => simp [total,advance]
  | succ a ih =>
    rw [Nat.add_succ]
    change cost y + total (b+a) (y^5%19) = (cost y + total a (y^5%19)) + total b (advance a (y^5%19))
    rw [ih]; omega

/-- Each six-step block adds exactly 180 seed primes to the necessary count. -/
theorem full_block : ∀ r : Fin 19, r.val^9%19=1 → r.val^3%19 ≠ 1 →
    advance 6 r.val = r.val ∧ total 6 r.val = 180 := by decide

theorem six_more {r : Fin 19} (root : r.val^9%19=1) (primitive : r.val^3%19≠1) (b : Nat) :
    total (b+6) r.val = 180 + total b r.val := by
  obtain ⟨back,add⟩ := full_block r root primitive
  rw [split_total 6 b, back, add]

theorem blocks {r : Fin 19} (root : r.val^9%19=1) (primitive : r.val^3%19≠1)
    (blocks rest : Nat) : total (rest+6*blocks) r.val = 180*blocks + total rest r.val := by
  induction blocks with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ,Nat.mul_succ,← Nat.add_assoc,six_more root primitive,ih]
    omega

/-- Exact partial sums of the six sectors at dyadic level twenty-four. -/
theorem level24_prefixes :
    ∀ j : Fin 7, total j.val 4 = [0,36,54,90,126,162,180][j.val]! := by decide

theorem level24_exact (s : Nat) : 18 + total s 4 =
    18 + 180*(s/6) + [0,36,54,90,126,162,180][s%6]! := by
  have total_eq := blocks (r := (⟨4, by decide⟩ : Fin 19)) (by decide) (by decide) (s/6) (s%6)
  have remainder := level24_prefixes (⟨s%6, by omega⟩ : Fin 7)
  change total (s%6 + 6*(s/6)) 4 = 180*(s/6) + total (s%6) 4 at total_eq
  change total (s%6) 4 = [0,36,54,90,126,162,180][s%6]! at remainder
  rw [Nat.mod_add_div, remainder] at total_eq
  rw [total_eq]
  omega

end PowerFiveChainCounts
