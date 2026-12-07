import FiveModSixGrid

namespace Erdos132.ObserverPaletteCut
open Erdos132.CircleSpokeTable Erdos132.CircleSpokeOrders Erdos132.CircleSpokeGrid
open Erdos132.CircleSpokePhysicalRows Erdos132.CyclotomicPhysicalSpokes
open Erdos132.CircleSpokeResidues Erdos132.CircleSpokeShift Erdos132.CircleSpokeDenseCriterion
open Erdos132.SplitCircle
open scoped Classical

/-- For a noncentral point outside a regular circle of order 7 through 51,
twice the number of available physical lengths is at least the number
of occupied vertices plus the number of old chord labels. -/
theorem no_observer {t : ℕ} (lo : 7≤t) (hi : t≤51) {z : ℂ} (hz : IsPrimitiveRoot z t)
    (A : Finset (Fin t)) (halfSize : t<2*A.card) (x : ℂ) (nc : x≠0) (oc : ‖x‖≠1)
    (L : Finset ℝ) (deficit : 2*L.card<A.card+t/2)
    (chords : ∀i∈A,∀j∈A,i≠j→dist (z^i.val) (z^j.val)∈L)
    (spokes : ∀i∈A,dist x (z^i.val)∈L) : False := by
  classical
  obtain ⟨s,seq,upper,_,checked,prime,large,ht,hg⟩ := FiveModSixGrid.rows t lo hi
  subst t
  letI : Fact s.prime.Prime := ⟨prime⟩
  let B := halfSites s.order
  let chordAt (e : Fin s.order) := dist 1 (z^e.val)
  let C := B.image chordAt
  let f (i : Fin s.order) := dist x (z^i.val)
  have hc : C.card=s.order/2 := half_spectrum_card ht hz
  have hA : A.card≤s.order := (Finset.card_le_univ A).trans_eq (Fintype.card_fin _)
  have half : s.order<2*A.card := halfSize
  have inL : C⊆L := by
    intro v hv
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨i,ai,j,aj,ne,eq⟩ := old_realized ht hz A half (half_bounds he).1
    exact eq ▸ chords i ai j aj ne
  have diff : A.image f \ C ⊆ L \ C := by
    intro y hy
    obtain ⟨hA,hC⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨i,mem,rfl⟩ := Finset.mem_image.mp hA
    exact Finset.mem_sdiff.mpr ⟨spokes i mem,hC⟩
  have budget : (A.image f \ C).card≤L.card-s.order/2 := by
    have bound := Finset.card_le_card diff
    rw [Finset.card_sdiff_of_subset inL,hc] at bound
    omega
  let V := A.filter (fun a => f a∈C)
  have cut := Finset.card_filter_add_card_filter_not (s:=A) (fun a => f a∈C)
  have unused := unlisted_count A f C (real_fiber ht hz x nc)
  have enoughOld := Finset.card_le_card inL
  rw [hc] at enoughOld
  have three : 2<V.card := by
    change 2<(A.filter (fun a => f a∈C)).card
    omega
  obtain ⟨a,b,c,va,vb,vc,ab,ac,bc⟩ := Finset.two_lt_card_iff.mp three
  have pin (j : Fin s.order) (mem : j∈V) :
      ∃ e∈B, f j=chordAt e := by
    obtain ⟨e,he,eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp mem).2
    exact ⟨e,he,eq.symm⟩
  obtain ⟨d,bd,ad⟩ := pin a va
  obtain ⟨e,be,ae⟩ := pin b vb
  obtain ⟨k,bk,ak⟩ := pin c vc
  let I : Fin 3 → Fin s.order := ![a,b,c]
  let E : Fin 3 → Fin s.order := ![d,e,k]
  have inject : Function.Injective I := by
    intro u v eq
    have ba := ab.symm
    have ca := ac.symm
    have cb := bc.symm
    fin_cases u <;> fin_cases v <;> simp_all [I]
  have selected (u : Fin 3) : dist x (z^(I u).val)=dist 1 (z^(E u).val) := by
    fin_cases u
    · exact ad
    · exact ae
    · exact ak
  let Bp := B.image (fun b => chord (root s b.val))
  have old (b : ZMod s.prime) (h : b∈Bp) : b.val∈oldCodes s := by
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
    exact old_code_mem s hg.pow_eq_one e.isLt (half_mem_old s ht he)
  obtain ⟨q,qc,qo,pins,qbudget⟩ := Erdos132.CyclotomicSpokeBudget.physical_budget large ht hz
    hg.eq_orderOf.symm x nc oc I E inject selected A B budget
  let d := chord (root s (E 0).val)
  have od := old d (Finset.mem_image_of_mem _ bd)
  have nz : d≠0 := by
    intro zero
    have vr : validParameters s=true :=
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
    have no := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp vr).1).2
    have mem : (0:Nat)∈oldCodes s := by simpa [zero] using od
    have yes : (oldCodes s).contains 0=true := List.contains_iff_mem.mpr mem
    simp [yes] at no
  have cap := field_capacity s ht hg q qc A Bp old qbudget
  have hit := arbitrary_pin s checked ht hg q (I 0) d od nz (pins 0) qc qo
  omega

end Erdos132.ObserverPaletteCut
#print axioms Erdos132.ObserverPaletteCut.no_observer
