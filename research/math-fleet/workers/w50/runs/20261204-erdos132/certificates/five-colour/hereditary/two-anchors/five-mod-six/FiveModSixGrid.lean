import CircleSpokeDenseCriterion
import CircleSpokeBank

namespace Erdos132.FiveModSixGrid
open Erdos132.CircleSpokeTable Erdos132.CircleSpokeOrders Erdos132.CircleSpokeGrid
open Erdos132.CircleSpokePhysicalRows Erdos132.CyclotomicPhysicalSpokes
open Erdos132.CircleSpokeResidues Erdos132.CircleSpokeShift Erdos132.CircleSpokeDenseCriterion
open Erdos132.SplitCircle
open scoped Classical

/-- The existing primary certificates distinguish the parity in the single
tight case t=4k+3. All admissible ambient orders are handled together. -/
theorem rows (t : ℕ) (lo : 7≤t) (hi : t≤51) :
    ∃s : Row, s.order=t ∧ s.upper≤s.order/2 ∧
      (s.order%4=3→s.upper<s.order/2) ∧ certified s=true ∧ s.prime.Prime ∧
      3<s.prime ∧ 0<s.order ∧ IsPrimitiveRoot (s.generator : ZMod s.prime) s.order := by
  interval_cases t
  · exact ⟨⟨7,43,21,2⟩,rfl,by decide,by decide,order7,row_properties (by decide +kernel)⟩
  · exact ⟨⟨8,17,9,4⟩,rfl,by decide,by decide,order8,row_properties (by decide +kernel)⟩
  · exact ⟨⟨9,19,4,4⟩,rfl,by decide,by decide,order9,row_properties (by decide +kernel)⟩
  · exact ⟨⟨10,31,27,5⟩,rfl,by decide,by decide,order10,row_properties (by decide +kernel)⟩
  · exact ⟨⟨11,67,64,4⟩,rfl,by decide,by decide,order11,row_properties (by decide +kernel)⟩
  · exact ⟨⟨12,13,2,6⟩,rfl,by decide,by decide,order12,row_properties (by decide +kernel)⟩
  · exact ⟨⟨13,53,16,6⟩,rfl,by decide,by decide,order13,row_properties (by decide +kernel)⟩
  · exact ⟨⟨14,43,8,7⟩,rfl,by decide,by decide,order14,row_properties (by decide +kernel)⟩
  · exact ⟨⟨15,31,9,6⟩,rfl,by decide,by decide,order15,row_properties (by decide +kernel)⟩
  · exact ⟨⟨16,97,8,8⟩,rfl,by decide,by decide,order16,row_properties (by decide +kernel)⟩
  · exact ⟨⟨17,103,64,8⟩,rfl,by decide,by decide,order17,row_properties (by decide +kernel)⟩
  · exact ⟨⟨18,37,4,9⟩,rfl,by decide,by decide,order18,row_properties (by decide +kernel)⟩
  · exact ⟨⟨19,191,69,8⟩,rfl,by decide,by decide,order19,row_properties (by decide +kernel)⟩
  · exact ⟨⟨20,41,36,10⟩,rfl,by decide,by decide,order20,row_properties (by decide +kernel)⟩
  · exact ⟨⟨21,43,9,10⟩,rfl,by decide,by decide,order21,row_properties (by decide +kernel)⟩
  · exact ⟨⟨22,67,8,11⟩,rfl,by decide,by decide,order22,row_properties (by decide +kernel)⟩
  · exact ⟨⟨23,47,4,10⟩,rfl,by decide,by decide,order23,row_properties (by decide +kernel)⟩
  · exact ⟨⟨24,73,52,12⟩,rfl,by decide,by decide,order24,row_properties (by decide +kernel)⟩
  · exact ⟨⟨25,101,16,12⟩,rfl,by decide,by decide,order25,row_properties (by decide +kernel)⟩
  · exact ⟨⟨26,53,4,13⟩,rfl,by decide,by decide,order26,row_properties (by decide +kernel)⟩
  · exact ⟨⟨27,109,81,12⟩,rfl,by decide,by decide,order27,row_properties (by decide +kernel)⟩
  · exact ⟨⟨28,113,81,14⟩,rfl,by decide,by decide,order28,row_properties (by decide +kernel)⟩
  · exact ⟨⟨29,59,4,14⟩,rfl,by decide,by decide,order29,row_properties (by decide +kernel)⟩
  · exact ⟨⟨30,61,4,15⟩,rfl,by decide,by decide,order30,row_properties (by decide +kernel)⟩
  · exact ⟨⟨31,311,91,14⟩,rfl,by decide,by decide,order31,row_properties (by decide +kernel)⟩
  · exact ⟨⟨32,97,28,16⟩,rfl,by decide,by decide,order32,row_properties (by decide +kernel)⟩
  · exact ⟨⟨33,67,4,16⟩,rfl,by decide,by decide,order33,row_properties (by decide +kernel)⟩
  · exact ⟨⟨34,103,27,17⟩,rfl,by decide,by decide,order34,row_properties (by decide +kernel)⟩
  · exact ⟨⟨35,71,4,16⟩,rfl,by decide,by decide,order35,row_properties (by decide +kernel)⟩
  · exact ⟨⟨36,73,25,18⟩,rfl,by decide,by decide,order36,row_properties (by decide +kernel)⟩
  · exact ⟨⟨37,149,16,18⟩,rfl,by decide,by decide,order37,row_properties (by decide +kernel)⟩
  · exact ⟨⟨38,191,38,19⟩,rfl,by decide,by decide,order38,row_properties (by decide +kernel)⟩
  · exact ⟨⟨39,157,81,18⟩,rfl,by decide,by decide,order39,row_properties (by decide +kernel)⟩
  · exact ⟨⟨40,241,41,20⟩,rfl,by decide,by decide,order40,row_properties (by decide +kernel)⟩
  · exact ⟨⟨41,83,4,20⟩,rfl,by decide,by decide,order41,row_properties (by decide +kernel)⟩
  · exact ⟨⟨42,127,27,21⟩,rfl,by decide,by decide,order42,row_properties (by decide +kernel)⟩
  · exact ⟨⟨43,173,16,20⟩,rfl,by decide,by decide,order43,row_properties (by decide +kernel)⟩
  · exact ⟨⟨44,89,9,22⟩,rfl,by decide,by decide,order44,row_properties (by decide +kernel)⟩
  · exact ⟨⟨45,181,16,21⟩,rfl,by decide,by decide,order45,row_properties (by decide +kernel)⟩
  · exact ⟨⟨46,139,8,22⟩,rfl,by decide,by decide,order46,row_properties (by decide +kernel)⟩
  · exact ⟨⟨47,283,64,22⟩,rfl,by decide,by decide,order47,row_properties (by decide +kernel)⟩
  · exact ⟨⟨48,97,25,23⟩,rfl,by decide,by decide,order48,row_properties (by decide +kernel)⟩
  · exact ⟨⟨49,197,16,23⟩,rfl,by decide,by decide,order49,row_properties (by decide +kernel)⟩
  · exact ⟨⟨50,151,27,24⟩,rfl,by decide,by decide,order50,row_properties (by decide +kernel)⟩
  · exact ⟨⟨51,103,4,24⟩,rfl,by decide,by decide,order51,row_properties (by decide +kernel)⟩

/-- At least 4k+3 regular vertices among 6k+5 ambient sites rule out an exterior
noncentral observer for all orders below the analytic cutoff. The three-site
specialization follows the W50 SevenOnGrid proof by the dense-circle contributor. -/
theorem no_observer {t k : ℕ} (hk : 1≤k) (lo : 4*k+3≤t) (hi : t≤51) (tn : t≤6*k+5) {z : ℂ} (hz : IsPrimitiveRoot z t)
    (A : Finset (Fin t)) (enough : 4*k+3≤A.card) (x : ℂ) (nc : x≠0) (oc : ‖x‖≠1)
    (L : Finset ℝ) (few : L.card≤3*k+2)
    (chords : ∀ i∈A, ∀ j∈A, i≠j → dist (z^i.val) (z^j.val) ∈ L)
    (spokes : ∀ i∈A, dist x (z^i.val) ∈ L) : False := by
  classical
  obtain ⟨s,seq,upper,strict,checked,prime,large,ht,hg⟩ := rows t (by omega) hi
  subst t
  have room : s.upper+2*(3*k+2-s.order/2)<4*k+3 := by
    by_cases eq : s.order=4*k+3
    · have odd : s.order%4=3 := by omega
      have sharp:=strict odd
      omega
    · omega
  letI : Fact s.prime.Prime := ⟨prime⟩
  let B := halfSites s.order
  let chordAt (e : Fin s.order) := dist 1 (z^e.val)
  let C := B.image chordAt
  let f (i : Fin s.order) := dist x (z^i.val)
  have hc : C.card=s.order/2 := half_spectrum_card ht hz
  have hA : A.card≤s.order := (Finset.card_le_univ A).trans_eq (Fintype.card_fin _)
  have half : s.order<2*A.card := by omega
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
  have budget : (A.image f \ C).card≤3*k+2-s.order/2 := by
    have bound := Finset.card_le_card diff
    rw [Finset.card_sdiff_of_subset inL,hc] at bound
    omega
  let V := A.filter (fun a => f a∈C)
  have cut := Finset.card_filter_add_card_filter_not (s:=A) (fun a => f a∈C)
  have unused := unlisted_count A f C (real_fiber ht hz x nc)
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

#print axioms Erdos132.FiveModSixGrid.rows
#print axioms Erdos132.FiveModSixGrid.no_observer

end Erdos132.FiveModSixGrid
