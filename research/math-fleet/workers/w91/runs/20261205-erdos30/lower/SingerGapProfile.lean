import SingerShortGapPairs
import CanonicalLindstrom
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! The sum of short-gap counts measures the loss from packing all gaps
as the k largest distinct integers below a fixed cap. -/

namespace W91.SingerGapProfile

open W91.SingerCyclicLags W91.SingerShortGapPairs
open scoped BigOperators

private theorem clipped_triangle (S : Finset ℕ) (k : ℕ) (hS : S.card=k)
    (hp : ∀ x ∈ S, 1≤x) : k*(k+1) ≤ 2*∑ x ∈ S, min x k := by
  classical
  let V := Finset.Icc 1 k
  have hv : V.card=k := by simp only [V,Nat.card_Icc,Nat.add_sub_cancel]
  have hcount : (V \ S).card=(S \ V).card :=
    Finset.card_sdiff_eq_card_sdiff_iff.mpr (hv.trans hS.symm)
  have hlo : (∑ x ∈ V \ S, x) ≤ (S \ V).card*k := calc
    _ ≤ ∑ _x ∈ V \ S, k := Finset.sum_le_sum fun x hx =>
      (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1).2
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,hcount]
  have hhi : (∑ x ∈ S \ V, min x k)=(S \ V).card*k := calc
    _ = ∑ _x ∈ S \ V, k := Finset.sum_congr rfl fun x hx => by
      obtain ⟨hxs,hxv⟩ := Finset.mem_sdiff.mp hx
      have hgt : k<x := by
        by_contra! hle
        exact hxv (Finset.mem_Icc.mpr ⟨hp x hxs,hle⟩)
      exact min_eq_right hgt.le
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]
  have hcommon : (∑ x ∈ V ∩ S, x)=∑ x ∈ S ∩ V, min x k := by
    rw [Finset.inter_comm V S]
    exact Finset.sum_congr rfl fun x hx =>
      (min_eq_left ((Finset.mem_Icc.mp (Finset.mem_inter.mp hx).2).2)).symm
  have hb := W91.CanonicalLindstrom.sum_ge_tri V (fun x hx => (Finset.mem_Icc.mp hx).1)
  rw [hv] at hb
  have h₁ := Finset.sum_inter_add_sum_sdiff V S (fun x => x)
  have h₂ := Finset.sum_inter_add_sum_sdiff S V (fun x => min x k)
  rw [hcommon] at h₁
  rw [hhi] at h₂
  omega

variable {k M : ℕ} [NeZero k] [NeZero M]

def lowMass (p : ZMod k → ZMod M) (B : ℕ) : ℕ :=
  ∑ h ∈ Finset.range B, (shortIndices p h).card

private theorem step_sum (B g : ℕ) :
    (∑ h ∈ Finset.range B, if g≤h then 1 else 0)=B-g := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Finset.sum_range_succ,ih]
    by_cases h : g≤B
    · rw [if_pos h]; omega
    · rw [if_neg h]; omega

theorem lowMass_eq (p : ZMod k → ZMod M) (B : ℕ) :
    lowMass p B = ∑ i : ZMod k, B-distance p i 1 := calc
  _ = ∑ h ∈ Finset.range B, ∑ i : ZMod k, if distance p i 1≤h then 1 else 0 :=
    Finset.sum_congr rfl fun h _ => Finset.card_filter _ _
  _ = ∑ i : ZMod k, ∑ h ∈ Finset.range B, if distance p i 1≤h then 1 else 0 := Finset.sum_comm
  _ = _ := Finset.sum_congr rfl fun i _ => step_sum B (distance p i 1)

/-- This supplies the actual integer Q used in both Singer and Bose count inequalities. -/
theorem cap_with_profile {p : ZMod k → ZMod M} (hp : ordered p) (hs : IsSidon (Set.range p))
    (hk : 1<k) (G : ℕ) (hcap : ∀ i, distance p i 1≤G) :
    2*(M+lowMass p (G+1-k))+k*(k-1) ≤ 2*(k*G) := by
  classical
  let g (i : ZMod k) := distance p i 1
  let f (i : ZMod k) := G+1-g i
  have hi : Function.Injective g := by
    intro i j h
    have he : (i,(0:Fin 1))=(j,(0:Fin 1)) := lag_injective hp hs 1 hk h
    exact congrArg Prod.fst he
  have hf : Function.Injective f := by
    intro i j he
    have h₁ : g i ≤ G := hcap i
    have h₂ : g j ≤ G := hcap j
    dsimp only [f] at he
    exact hi (by omega)
  have hcard : (Finset.univ.image f).card=k := by
    rw [Finset.card_image_of_injective _ hf,Finset.card_univ,ZMod.card]
  have htri := clipped_triangle (Finset.univ.image f) k hcard (fun z hz => by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    have h := hcap i
    dsimp only [f,g]
    omega)
  rw [Finset.sum_image (fun _ _ _ _ h => hf h)] at htri
  have hmean : (∑ i : ZMod k, g i)=M := by simpa only [g,Nat.one_mul] using sum_distance hp 1 hk
  have htotal : (∑ i : ZMod k, min (f i) k) + lowMass p (G+1-k) + M = k*(G+1) := calc
    _ = (∑ i : ZMod k, min (f i) k) + (∑ i : ZMod k, (G+1-k)-g i) + (∑ i : ZMod k, g i) := by
      rw [lowMass_eq,hmean]
    _ = ∑ i : ZMod k, (min (f i) k + ((G+1-k)-g i) + g i) := by
      simp only [Finset.sum_add_distrib]
    _ = ∑ _i : ZMod k, (G+1) := Finset.sum_congr rfl fun i _ => by
      have hgi : g i≤G := hcap i
      rcases le_total (f i) k with h | h
      · rw [min_eq_left h]
        dsimp only [f] at h ⊢
        omega
      · rw [min_eq_right h]
        dsimp only [f] at h
        omega
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
  have hr : k*(k-1)+2*k=k*(k+1) := calc
    _ = k*((k-1)+1+1) := by ring
    _ = _ := by rw [Nat.sub_add_cancel (show 1≤k by omega)]
  rw [Nat.mul_add,Nat.mul_one] at htotal
  omega

end W91.SingerGapProfile
