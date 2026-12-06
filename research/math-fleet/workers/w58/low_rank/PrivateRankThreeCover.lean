import Mathlib

/-! Two square-free opposite-pair rows with high density and at most
eight equiprobable linear-probe values cannot have a joint vacant square. -/

open Finset
namespace MathFleet.W58.PrivateRankThreeCover

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev Site := Fin 8
abbrev Mask := Fin 256

def value (m : Mask) (u : Site) : Bool := (((m.val >>> u.val) &&& 1) == 1)

def shift (u d : Site) : Site := ⟨(u.val ^^^ d.val) % 8, Nat.mod_lt _ (by decide)⟩

def support (m : Mask) : Finset Site := univ.filter fun u => value m u = true

def occupied (m : Mask) (d : Site) : Finset Site :=
  univ.filter fun u => value m u = true ∧ value m (shift u d) = true

def missing (m : Mask) (d : Site) (u : Site) : Prop :=
  value m u = false ∧ value m (shift u d) = false

instance (m : Mask) (d u : Site) : Decidable (missing m d u) := by
  unfold missing
  infer_instance

theorem occupied_half : ∀ (m : Mask) (d : Site), 5 ≤ (support m).card →
    (∃ u, missing m d u) → 4 ≤ (occupied m d).card := by
  decide +kernel

theorem occupied_spec (m : Mask) (d u : Site) :
    u ∈ occupied m d ↔ value m u = true ∧ value m (shift u d) = true := by
  simp [occupied]

def Uniform {E : Type*} [Fintype E] (p : E → Site) (k : Nat) : Prop :=
  ∀ s : Finset Site, (univ.filter fun x => p x ∈ s).card = k * s.card

/-- The two probes can have arbitrary joint dependence. The lift and uniform
marginal assumptions also allow rows of smaller rank, by adding unused bits. -/
theorem no_joint_vacancy {E : Type*} [Fintype E]
    (p q : E → Site) (k : Nat) (hp : Uniform p k) (hq : Uniform q k)
    (m n : Mask) (a b : Site) (hm : 5 ≤ (support m).card)
    (hn : 5 ≤ (support n).card)
    (hfree : ∀ x, ¬ (p x ∈ occupied m a ∧ q x ∈ occupied n b)) (x : E) :
    ¬ (missing m a (p x) ∧ missing n b (q x)) := by
  classical
  rintro ⟨h₁,h₂⟩
  let P : Finset E := univ.filter fun y => p y ∈ occupied m a
  let Q : Finset E := univ.filter fun y => q y ∈ occupied n b
  have hP (y : E) : y ∈ P ↔ p y ∈ occupied m a := by simp [P]
  have hQ (y : E) : y ∈ Q ↔ q y ∈ occupied n b := by simp [Q]
  have dis : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro y hy hz
    exact hfree y ⟨(hP y).mp hy, (hQ y).mp hz⟩
  have nP : x ∉ P := by
    intro hx
    have he := ((occupied_spec m a (p x)).mp ((hP x).mp hx)).1
    exact Bool.noConfusion (h₁.1.symm.trans he)
  have nQ : x ∉ Q := by
    intro hx
    have he := ((occupied_spec n b (q x)).mp ((hQ x).mp hx)).1
    exact Bool.noConfusion (h₂.1.symm.trans he)
  have sub : P ∪ Q ⊆ (univ : Finset E).erase x := by
    intro y hy
    apply Finset.mem_erase.mpr
    refine ⟨?_, mem_univ _⟩
    intro he
    subst y
    exact (Finset.mem_union.mp hy).elim nP nQ
  have total : Fintype.card E = k * 8 := by
    simpa using hp (univ : Finset Site)
  have lowP : k * 4 ≤ P.card := by
    exact (Nat.mul_le_mul_left k (occupied_half m a hm ⟨p x,h₁⟩)).trans_eq
      (hp (occupied m a)).symm
  have lowQ : k * 4 ≤ Q.card := by
    exact (Nat.mul_le_mul_left k (occupied_half n b hn ⟨q x,h₂⟩)).trans_eq
      (hq (occupied n b)).symm
  have hcap := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis, Finset.card_erase_of_mem (mem_univ x),
    Finset.card_univ] at hcap
  have hpos : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨x⟩
  omega

/-- Row flags read at the actual root and its marked partner. -/
theorem parity_rows_cover {E : Type*} [Fintype E] (T : E → E)
    (p q : E → Site) (k : Nat) (hp : Uniform p k) (hq : Uniform q k)
    (m n : Mask) (a b : Site) (hm : 5 ≤ (support m).card)
    (hn : 5 ≤ (support n).card)
    (pa : ∀ x, p (T x) = shift (p x) a) (qb : ∀ x, q (T x) = shift (q x) b)
    (hfree : ∀ x, ¬ (value m (p x) = true ∧ value m (p (T x)) = true ∧
                      value n (q x) = true ∧ value n (q (T x)) = true)) (x : E) :
    ¬ (value m (p x) = false ∧ value m (p (T x)) = false ∧
       value n (q x) = false ∧ value n (q (T x)) = false) := by
  have hf (y : E) : ¬ (p y ∈ occupied m a ∧ q y ∈ occupied n b) := by
    rintro ⟨h₁,h₂⟩
    obtain ⟨h₃,h₄⟩ := (occupied_spec m a (p y)).mp h₁
    obtain ⟨h₅,h₆⟩ := (occupied_spec n b (q y)).mp h₂
    exact hfree y ⟨h₃, (pa y).symm ▸ h₄, h₅, (qb y).symm ▸ h₆⟩
  rintro ⟨h₁,h₂,h₃,h₄⟩
  exact no_joint_vacancy p q k hp hq m n a b hm hn hf x
    ⟨⟨h₁, pa x ▸ h₂⟩, ⟨h₃, qb x ▸ h₄⟩⟩

#print axioms occupied_half
#print axioms no_joint_vacancy
#print axioms parity_rows_cover

end MathFleet.W58.PrivateRankThreeCover
