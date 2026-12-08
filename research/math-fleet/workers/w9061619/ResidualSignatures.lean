import DoubleCorner10

namespace PentominoSigned.ResidualSignatures

open DoubleCorner10

/-- The six changes in the two differences against stripe 2 along one axis. -/
def direction (i : Fin 6) : Int × Int :=
  match i.val with
  | 0 => (1, 0)
  | 1 => (-1, 0)
  | 2 => (0, 1)
  | 3 => (0, -1)
  | 4 => (1, 1)
  | _ => (-1, -1)

def together (r c : Fin 6) : Charge :=
  ⟨(direction r).1, (direction r).2, (direction c).1, (direction c).2⟩

def ball (n : Nat) (x y : Int) : Prop :=
  -(n : Int) ≤ x ∧ x ≤ n ∧ -(n : Int) ≤ y ∧ y ≤ n ∧
  -(n : Int) ≤ x - y ∧ x - y ≤ n

/-- With exactly one hole the origin is the only missing lattice point. -/
def admitted (n : Nat) (x y : Int) : Prop :=
  ball n x y ∧ (n = 1 → x ≠ 0 ∨ y ≠ 0)

/-- The sum of exactly n actual modulo-six cell contributions, allowing repetition. -/
def sites : Nat → Charge → Prop
  | 0, s => s = ⟨0, 0, 0, 0⟩
  | n + 1, s => ∃ r c : Fin 6, sites n (minus s (point r.val c.val))

private theorem every_point : ∀ r c : Fin 6, ∃ u v : Fin 6,
    point r.val c.val = together u v := by decide +kernel

private theorem every_pair : ∀ u v : Fin 6, ∃ r c : Fin 6,
    point r.val c.val = together u v := by decide +kernel

private theorem one (u : Fin 6) : admitted 1 (direction u).1 (direction u).2 := by
  have all : ∀ v : Fin 6, admitted 1 (direction v).1 (direction v).2 := by
    unfold admitted ball
    decide +kernel
  exact all u

private theorem split_one : ∀ u : Fin 6, ∃ v : Fin 6,
    admitted 1 ((direction u).1 - (direction v).1) ((direction u).2 - (direction v).2) := by
  unfold admitted ball
  decide +kernel

private theorem grow {n : Nat} {x y : Int} (u : Fin 6)
    (h : admitted n (x - (direction u).1) (y - (direction u).2)) :
    admitted (n + 1) x y := by
  obtain ⟨hb, _⟩ := h
  obtain ⟨hu, hne⟩ := one u
  have hnz := hne rfl
  unfold ball at hb hu
  constructor
  · unfold ball
    omega
  · intro hn
    omega

private theorem toward_origin {n : Nat} {x y : Int}
    (h : ball (n + 1) x y) (nonempty : n ≠ 0 ∨ x ≠ 0 ∨ y ≠ 0) :
    ∃ u : Fin 6, ball n (x - (direction u).1) (y - (direction u).2) := by
  unfold ball at h
  by_cases xp : 0 < x
  · by_cases yp : 0 < y
    · refine ⟨4, ?_⟩
      change ball n (x - 1) (y - 1)
      unfold ball
      omega
    · refine ⟨0, ?_⟩
      change ball n (x - 1) (y - 0)
      unfold ball
      omega
  · by_cases xn : x < 0
    · by_cases yn : y < 0
      · refine ⟨5, ?_⟩
        change ball n (x - (-1)) (y - (-1))
        unfold ball
        omega
      · refine ⟨1, ?_⟩
        change ball n (x - (-1)) (y - 0)
        unfold ball
        omega
    · by_cases yp : 0 < y
      · refine ⟨2, ?_⟩
        change ball n (x - 0) (y - 1)
        unfold ball
        omega
      · by_cases yn : y < 0
        · refine ⟨3, ?_⟩
          change ball n (x - 0) (y - (-1))
          unfold ball
          omega
        · refine ⟨0, ?_⟩
          change ball n (x - 1) (y - 0)
          unfold ball
          omega

private theorem shrink {n : Nat} {x y : Int} (h : admitted (n + 1) x y) :
    ∃ u : Fin 6, admitted n (x - (direction u).1) (y - (direction u).2) := by
  obtain ⟨hb, hnz⟩ := h
  have nonempty : n ≠ 0 ∨ x ≠ 0 ∨ y ≠ 0 := by
    by_cases h0 : n = 0
    · exact Or.inr (hnz (by omega))
    · exact Or.inl h0
  obtain ⟨u, hu⟩ := toward_origin hb nonempty
  by_cases good : n = 1 → x - (direction u).1 ≠ 0 ∨ y - (direction u).2 ≠ 0
  · exact ⟨u, hu, good⟩
  · have h1 : n = 1 := by
      by_cases hn : n = 1
      · exact hn
      · exact False.elim (good (fun eq => False.elim (hn eq)))
    have hx : x = (direction u).1 := by
      by_cases eq : x = (direction u).1
      · exact eq
      · exact False.elim (good (fun _ => Or.inl (by omega)))
    have hy : y = (direction u).2 := by
      by_cases eq : y = (direction u).2
      · exact eq
      · exact False.elim (good (fun _ => Or.inr (by omega)))
    rw [h1, hx, hy]
    exact split_one u

/-- The horizontal and vertical stripe tests together characterize the charges
of exactly n residual cell residues. No geometric packing premise is used. -/
theorem sites_iff (n : Nat) (s : Charge) :
    sites n s ↔ admitted n s.r0 s.r1 ∧ admitted n s.c0 s.c1 := by
  induction n generalizing s with
  | zero =>
    cases s
    simp only [sites, Charge.mk.injEq, admitted, ball] <;> omega
  | succ n ih =>
    constructor
    · intro all
      obtain ⟨r, c, h⟩ := all
      obtain ⟨u, v, eq⟩ := every_point r c
      have rest := (ih _).mp h
      rw [eq] at rest
      exact ⟨grow u rest.1, grow v rest.2⟩
    · intro both
      obtain ⟨hr, hc⟩ := both
      obtain ⟨u, hu⟩ := shrink hr
      obtain ⟨v, hv⟩ := shrink hc
      obtain ⟨r, c, eq⟩ := every_pair u v
      refine ⟨r, c, (ih _).mpr ?_⟩
      rw [eq]
      exact ⟨hu, hv⟩

#print axioms PentominoSigned.ResidualSignatures.sites_iff
end PentominoSigned.ResidualSignatures
