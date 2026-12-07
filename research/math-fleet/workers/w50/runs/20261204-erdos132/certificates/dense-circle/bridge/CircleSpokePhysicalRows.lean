import CircleSpokeFieldHits
import CyclotomicSpokeBudget

namespace Erdos132.CircleSpokePhysicalRows

open Erdos132.SplitCircle Erdos132.CircleSpokeTable Erdos132.CircleSpokeResidues
open scoped Classical

theorem spoke_fiber_le_two {K : Type*} [Field K] {t : ℕ} (ht : 0<t) {g : K}
    (hg : IsPrimitiveRoot g t) (q : K × K) (nc : q≠(0,0))
    (A : Finset (Fin t)) (d : K) : (A.filter (fun j => square q (g^j.val)=d)).card ≤ 2 := by
  classical
  by_contra! many
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := Finset.two_lt_card_iff.mp many
  have ea := (Finset.mem_filter.mp ha).2
  have eb := (Finset.mem_filter.mp hb).2
  have ec := (Finset.mem_filter.mp hc).2
  have inj : Function.Injective (fun j : Fin t => g^j.val) :=
    fun i j eq => Fin.ext (hg.pow_inj i.isLt j.isLt eq)
  have nz := (hg.isUnit ht.ne').ne_zero
  have reconstruction := recover q (pow_ne_zero _ nz) (pow_ne_zero _ nz) (pow_ne_zero _ nz)
    (inj.ne ab.symm) (inj.ne ac.symm) (inj.ne bc)
  apply nc
  exact Prod.ext (by simpa [ea,eb,ec] using reconstruction.1) (by simpa [ea,eb,ec] using reconstruction.2)

theorem unlisted_count {X Y : Type*} (A : Finset X) (f : X → Y) (B : Finset Y)
    (fib : ∀ (S : Finset X) (y : Y), (S.filter (fun x => f x=y)).card ≤ 2) :
    (A.filter (fun x => f x∉B)).card ≤ 2*(A.image f \ B).card := by
  classical
  let S := A.filter (fun x => f x∉B)
  let T := A.image f \ B
  have maps : (S : Set X).MapsTo f T := by
    intro a h
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp h
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem f ha,hb⟩
  calc
    S.card = ∑ b ∈ T, (S.filter (fun x => f x=b)).card := Finset.card_eq_sum_card_fiberwise maps
    _ ≤ ∑ _b ∈ T, 2 := Finset.sum_le_sum (fun b _ => fib S b)
    _ = 2*T.card := by simp [Nat.mul_comm]

theorem measured_le_field_hits (s : Row) [Fact s.prime.Prime] (q : ZMod s.prime × ZMod s.prime)
    (A : Finset (Fin s.order)) (B : Finset (ZMod s.prime))
    (old : ∀ b∈B, b.val∈oldCodes s) :
    (A.filter (fun a => square q (root s a.val) ∈ B)).card ≤ fieldHits s q.1 q.2 := by
  classical
  let pred (j : ℕ) := (oldCodes s).contains (square q (root s j)).val
  have eq : (((List.range s.order).toFinset).filter (fun j => pred j=true)).card =
      fieldHits s q.1 q.2 := by
    simpa [pred,fieldHits,square] using
      ((List.nodup_range (n := s.order)).card_eq_countP (P := fun j => pred j=true))
  rw [←eq]
  apply Finset.card_le_card_of_injOn (fun a : Fin s.order => a.val) _ Fin.val_injective.injOn
  intro a ha
  refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_range.mpr a.isLt),?_⟩
  exact List.contains_iff_mem.mpr (old _ (Finset.mem_filter.mp ha).2)

theorem field_capacity (s : Row) [Fact s.prime.Prime] (ht : 0<s.order)
    (hg : IsPrimitiveRoot (s.generator : ZMod s.prime) s.order)
    (q : ZMod s.prime × ZMod s.prime) (nc : q≠(0,0))
    (A : Finset (Fin s.order)) (B : Finset (ZMod s.prime))
    (old : ∀ b∈B, b.val∈oldCodes s) {k : ℕ}
    (budget : ((A.image (fun a => square q (root s a.val))) \ B).card ≤ k) :
    A.card ≤ fieldHits s q.1 q.2 + 2*k := by
  classical
  let f (a : Fin s.order) := square q (root s a.val)
  have split := Finset.card_filter_add_card_filter_not (s:=A) (fun a => f a∈B)
  have covered := measured_le_field_hits s q A B old
  have newcount := unlisted_count A f B (spoke_fiber_le_two ht hg q nc)
  change (A.filter (fun a => f a∈B)).card ≤ _ at covered
  change (A.image f \ B).card ≤ k at budget
  omega

theorem hexagon_only (s : Row) [Fact s.prime.Prime] (cert : certified s=true)
    (large : 3<s.prime) (ht : 0<s.order) {z : ℂ} (hz : IsPrimitiveRoot z s.order)
    (hg : IsPrimitiveRoot (s.generator : ZMod s.prime) s.order)
    (x : ℂ) (nc : x≠0) (oc : ‖x‖≠1) (A B : Finset (Fin s.order))
    (I E : Fin 3 → Fin s.order) (inj : Function.Injective I)
    (atOne : (I 0).val=0)
    (half : ∀ e∈B, e.val∈oldIndices s) (first : E 0∈ B)
    (three : ∀ a, dist x (z^(I a).val)=dist 1 (z^(E a).val))
    {n : ℕ} (hn : 5≤n) (hout : A.card<n) (hd : 2*n<3*A.card) (size : s.order≤n)
    (budget : ((A.image (fun a => dist x (z^a.val))) \
        B.image (fun b => dist 1 (z^b.val))).card ≤ n/2-s.order/2) :
    n=8 ∧ A.card=6 ∧ s.order=6 ∧ s.upper≤4 := by
  classical
  let Bp := B.image (fun b => chord (root s b.val))
  have old (b : ZMod s.prime) (h : b∈Bp) : b.val∈oldCodes s := by
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
    exact old_code_mem s hg.pow_eq_one e.isLt (half e he)
  obtain ⟨q,qc,qo,pins,qbudget⟩ := Erdos132.CyclotomicSpokeBudget.physical_budget large ht hz
    hg.eq_orderOf.symm x nc oc I E inj three A B budget
  let d := chord (root s (E 0).val)
  have dp : (q.1-1)*(q.2-1)=d := by
    simpa only [square,atOne,pow_zero,inv_one] using pins 0
  have od := old d (Finset.mem_image_of_mem _ first)
  have nz : d≠0 := by
    intro zero
    have vr : validParameters s=true :=
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cert).1).1
    have no := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp vr).1).2
    have mem : (0:Nat)∈oldCodes s := by simpa [zero] using od
    have yes : (oldCodes s).contains 0=true := List.contains_iff_mem.mpr mem
    simp [yes] at no
  have cap := field_capacity s ht hg q qc A Bp old qbudget
  have hit := field_hit_bound s cert hg.pow_eq_one q.1 q.2 d od nz dp qc qo
  have hsite : A.card ≤ s.order := (Finset.card_le_univ A).trans_eq (Fintype.card_fin _)
  rcases certified_cardinalities s cert hn hout hd size hsite with bad | yes
  · omega
  · exact yes

#print axioms Erdos132.CircleSpokePhysicalRows.spoke_fiber_le_two
#print axioms Erdos132.CircleSpokePhysicalRows.field_capacity
#print axioms Erdos132.CircleSpokePhysicalRows.hexagon_only

end Erdos132.CircleSpokePhysicalRows
