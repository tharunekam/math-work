import CircleSpokePhysicalRows

namespace Erdos132.CircleSpokeShift

open Erdos132.SplitCircle Erdos132.CircleSpokeTable Erdos132.CircleSpokeResidues
open Erdos132.CircleSpokePhysicalRows

variable {K : Type*} [Field K]

def turn (q : K × K) (u : K) : K × K := (q.1/u,q.2*u)

theorem rotated_square (q : K × K) {u r : K} (hu : u≠0) (hr : r≠0) :
    square (turn q u) (r/u)=square q r := by
  unfold square turn
  field_simp [hu,hr] <;> ring

theorem rotated_ordinary (q : K × K) {u : K} (hu : u≠0)
    (nc : q≠(0,0)) (off : q.1*q.2≠1) :
    turn q u≠(0,0) ∧ (turn q u).1*(turn q u).2≠1 := by
  constructor
  · intro eq
    have h₁ := congrArg Prod.fst eq
    have h₂ := congrArg Prod.snd eq
    change q.1/u=0 at h₁
    change q.2*u=0 at h₂
    exact nc (Prod.ext ((div_eq_zero_iff.mp h₁).resolve_right hu)
      ((mul_eq_zero.mp h₂).resolve_right hu))
  · intro eq
    apply off
    calc
      q.1*q.2 = (turn q u).1*(turn q u).2 := by
        unfold turn
        field_simp [hu]
      _ = 1 := eq

def shift (t a j : ℕ) := (j+(t-a))%t

theorem shifted_power {t : ℕ} (ht : 0<t) {g : K} (hg : IsPrimitiveRoot g t)
    (a : Fin t) (j : ℕ) : g^(shift t a.val j) = g^j/g^a.val := by
  have norm : g^((j+(t-a.val))%t)=g^(j+(t-a.val)) := by
    simpa only [←hg.eq_orderOf] using pow_mod_orderOf g (j+(t-a.val))
  rw [shift,norm,pow_add,Erdos132.CyclotomicExceptionalResidues.inverse_offset ht hg a,
    div_eq_mul_inv]

def positiveHits (s : Row) [Fact s.prime.Prime] (q : ZMod s.prime × ZMod s.prime) : Finset ℕ :=
  (List.range s.order).toFinset.filter fun j => (oldCodes s).contains (square q (root s j)).val

theorem hits_card (s : Row) [Fact s.prime.Prime] (q : ZMod s.prime × ZMod s.prime) :
    (positiveHits s q).card = fieldHits s q.1 q.2 := by
  simpa [positiveHits,fieldHits,square] using
    ((List.nodup_range (n:=s.order)).card_eq_countP
      (P := fun j => (oldCodes s).contains (square q (root s j)).val=true))

/-- Rotation permutes the sector indices by subtracting the pinned exponent
modulo the known order. This one-sided count suffices for a certified upper bound. -/
theorem rotate_all_hits (s : Row) [Fact s.prime.Prime] (ht : 0<s.order)
    (hg : IsPrimitiveRoot (s.generator : ZMod s.prime) s.order)
    (q : ZMod s.prime × ZMod s.prime) (a : Fin s.order) :
    fieldHits s q.1 q.2 ≤ fieldHits s (turn q (root s a.val)).1 (turn q (root s a.val)).2 := by
  rw [←hits_card s q,←hits_card s (turn q (root s a.val))]
  have nz := (hg.isUnit ht.ne').ne_zero
  have hu : root s a.val≠0 := pow_ne_zero _ nz
  have powShift (k : ℕ) : root s (shift s.order a.val k)=root s k/root s a.val :=
    shifted_power ht hg a k
  apply Finset.card_le_card_of_injOn (shift s.order a.val)
  · intro k hk
    obtain ⟨mem,hit⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_range.mpr (Nat.mod_lt _ ht)),?_⟩
    rw [powShift,rotated_square q hu (pow_ne_zero k nz)]
    exact hit
  · intro j hj k hk eq
    have jlt := List.mem_range.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hj).1)
    have klt := List.mem_range.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hk).1)
    have ep := congrArg (root s) eq
    rw [powShift,powShift] at ep
    have clear := congrArg (fun b => b * root s a.val) ep
    exact hg.pow_inj jlt klt (by simpa only [div_mul_cancel₀ _ hu] using clear)

/-- An old hit may occur at any polygon vertex, since the table uses every
direction once and a turn places that sight line at the residue 1. -/
theorem arbitrary_pin (s : Row) [Fact s.prime.Prime] (cert : certified s=true)
    (ht : 0<s.order) (hg : IsPrimitiveRoot (s.generator : ZMod s.prime) s.order)
    (q : ZMod s.prime × ZMod s.prime) (a : Fin s.order) (d : ZMod s.prime)
    (old : d.val∈oldCodes s) (nz : d≠0) (pin : square q (root s a.val)=d)
    (nc : q≠(0,0)) (off : q.1*q.2≠1) : fieldHits s q.1 q.2 ≤ s.upper := by
  have hu : root s a.val≠0 := pow_ne_zero _ (hg.isUnit ht.ne').ne_zero
  let v := turn q (root s a.val)
  have regular := rotated_ordinary q hu nc off
  have ps : square v 1=d := by
    simpa only [div_self hu] using (rotated_square q hu hu).trans pin
  have pv : (v.1-1)*(v.2-1)=d := by simpa only [square,inv_one] using ps
  exact (rotate_all_hits s ht hg q a).trans
    (field_hit_bound s cert hg.pow_eq_one v.1 v.2 d old nz pv regular.1 regular.2)

#print axioms Erdos132.CircleSpokeShift.rotated_square
#print axioms Erdos132.CircleSpokeShift.rotate_all_hits
#print axioms Erdos132.CircleSpokeShift.arbitrary_pin

end Erdos132.CircleSpokeShift
