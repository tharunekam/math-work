import CircleSpokeShift
import CircleSpokeOrders

namespace Erdos132.CircleSpokeGrid

open Erdos132.SplitCircle Erdos132.CircleSpokeTable Erdos132.CircleSpokeResidues
open Erdos132.CircleSpokePhysicalRows Erdos132.CircleSpokeShift
open Erdos132.CyclotomicPhysicalSpokes
open scoped Classical

theorem unnormalized (s : Row) [Fact s.prime.Prime] (cert : certified s=true)
    (large : 3<s.prime) (ht : 0<s.order) {z : ℂ} (hz : IsPrimitiveRoot z s.order)
    (hg : IsPrimitiveRoot (s.generator : ZMod s.prime) s.order)
    (x : ℂ) (nc : x≠0) (oc : ‖x‖≠1) (A B : Finset (Fin s.order))
    (I E : Fin 3 → Fin s.order) (inj : Function.Injective I)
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
  have hit := arbitrary_pin s cert ht hg q (I 0) d od nz (pins 0) qc qo
  have hsite : A.card ≤ s.order := (Finset.card_le_univ A).trans_eq (Fintype.card_fin _)
  rcases certified_cardinalities s cert hn hout hd size hsite with bad | yes
  · omega
  · exact yes


def halfEmbedding (t : ℕ) : Fin (t/2) ↪ Fin t where
  toFun i := ⟨i.val+1,by have := i.isLt; omega⟩
  inj' := by intro i j h; apply Fin.ext; simpa [Fin.ext_iff] using h

def halfSites (t : ℕ) := (Finset.univ : Finset (Fin (t/2))).map (halfEmbedding t)

theorem half_bounds {t : ℕ} {j : Fin t} (h : j∈halfSites t) :
    0<j.val ∧ j.val≤t/2 := by
  obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp h
  change 0<a.val+1 ∧ a.val+1≤t/2
  have := a.isLt
  omega

theorem half_mem_old (s : Row) (tpos : 0<s.order) {j : Fin s.order}
    (h : j∈halfSites s.order) : j.val∈oldIndices s := by
  obtain ⟨lo,hi⟩ := half_bounds h
  unfold oldIndices
  rw [List.range_eq_range',List.drop_range',List.take_range'_of_length_ge (by omega)]
  apply List.mem_range'_1.mpr
  constructor <;> omega

theorem distinct_half_chords {t : ℕ} (ht : 0<t) {z : ℂ} (hz : IsPrimitiveRoot z t) :
    Set.InjOn (fun j : Fin t => dist 1 (z^j.val)) (halfSites t) := by
  intro a ma b mb eq
  obtain ⟨pa,ua⟩ := half_bounds ma
  obtain ⟨pb,ub⟩ := half_bounds mb
  have un (k : ℕ) : ‖z^k‖=1 := by
    rw [norm_pow,Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one ht.ne',one_pow]
  have zn := (hz.isUnit ht.ne').ne_zero
  have za := pow_ne_zero a.val zn
  have zb := pow_ne_zero b.val zn
  have q : square (z^a.val,(z^a.val)⁻¹) 1 = square (z^b.val,(z^b.val)⁻¹) 1 := by
    rw [Erdos132.CyclotomicChordReflection.square_one _ za,
      Erdos132.CyclotomicChordReflection.square_one _ zb,
      polygon_chord _ (un _),polygon_chord _ (un _),eq]
  rcases equal_unit_chords one_ne_zero za zb q with same | inv
  · exact Fin.ext (hz.pow_inj a.isLt b.isLt same)
  · have power : z^(a.val+b.val)=1 := by simpa only [pow_add,one_pow] using inv
    have le := Nat.le_of_dvd (show 0<a.val+b.val by omega) ((hz.pow_eq_one_iff_dvd _).mp power)
    apply Fin.ext
    omega

theorem half_spectrum_card {t : ℕ} (ht : 0<t) {z : ℂ} (hz : IsPrimitiveRoot z t) :
    ((halfSites t).image (fun j => dist 1 (z^j.val))).card=t/2 := by
  rw [Finset.card_image_of_injOn (distinct_half_chords ht hz)]
  simp [halfSites]

def move (t : ℕ) (ht : 0<t) (e j : Fin t) : Fin t :=
  ⟨shift t e.val j.val,Nat.mod_lt _ ht⟩

theorem move_injective {t : ℕ} (ht : 0<t) {z : ℂ} (hz : IsPrimitiveRoot z t) (e : Fin t) :
    Function.Injective (move t ht e) := by
  intro j k eq
  have p := congrArg (fun a : Fin t => z^a.val) eq
  change z^(shift t e.val j.val)=z^(shift t e.val k.val) at p
  rw [shifted_power ht hz e j.val,shifted_power ht hz e k.val] at p
  have nz := pow_ne_zero e.val (hz.isUnit ht.ne').ne_zero
  have clear := congrArg (fun b => b*z^e.val) p
  apply Fin.ext
  apply hz.pow_inj j.isLt k.isLt
  simpa only [div_mul_cancel₀ _ nz] using clear

/-- Density greater than one half realizes every old polygon chord even
when several sites of the full primitive grid are missing. -/
theorem old_realized {t : ℕ} (ht : 0<t) {z : ℂ} (hz : IsPrimitiveRoot z t)
    (A : Finset (Fin t)) (dense : t < 2*A.card) {e : Fin t} (positive : 0<e.val) :
    ∃ j∈A, ∃ k∈A, j≠k ∧ dist (z^j.val) (z^k.val)=dist 1 (z^e.val) := by
  classical
  let f : Fin t ↪ Fin t := ⟨move t ht e, move_injective ht hz e⟩
  have overlap : (A ∩ A.map f).Nonempty := by
    apply Finset.inter_nonempty_of_card_lt_card_add_card
      (Finset.subset_univ A) (Finset.subset_univ (A.map f))
    simpa only [Finset.card_univ,Fintype.card_fin,Finset.card_map,two_mul] using dense
  obtain ⟨k,hk⟩ := overlap
  obtain ⟨hk,hf⟩ := Finset.mem_inter.mp hk
  obtain ⟨j,hj,hjk⟩ := Finset.mem_map.mp hf
  have shifted : z^k.val=z^j.val/z^e.val := by
    rw [←hjk]
    exact shifted_power ht hz e j.val
  have nz := pow_ne_zero e.val (hz.isUnit ht.ne').ne_zero
  have eqj : z^j.val=z^k.val*z^e.val := ((eq_div_iff nz).mp shifted).symm
  have knz := pow_ne_zero k.val (hz.isUnit ht.ne').ne_zero
  have distinct : j≠k := by
    intro eq
    rw [eq] at eqj
    apply hz.pow_ne_one_of_pos_of_lt positive.ne' e.isLt
    apply mul_left_cancel₀ knz
    simpa only [mul_one] using eqj.symm
  refine ⟨j,hj,k,hk,distinct,?_⟩
  have ku : ‖z^k.val‖=1 := by
    rw [norm_pow,Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one ht.ne',one_pow]
  rw [eqj,Complex.dist_eq,Complex.dist_eq]
  calc
    ‖z^k.val*z^e.val-z^k.val‖=‖z^k.val*(z^e.val-1)‖ := by congr 1; ring
    _=‖z^e.val-1‖ := by rw [norm_mul,ku,one_mul]
    _=‖1-z^e.val‖ := norm_sub_rev _ _

#print axioms Erdos132.CircleSpokeGrid.unnormalized
#print axioms Erdos132.CircleSpokeGrid.half_spectrum_card
#print axioms Erdos132.CircleSpokeGrid.old_realized

end Erdos132.CircleSpokeGrid
