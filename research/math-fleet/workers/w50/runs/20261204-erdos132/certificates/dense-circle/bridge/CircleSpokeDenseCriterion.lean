import CircleSpokeGrid

namespace Erdos132.CircleSpokeDenseCriterion

open Erdos132.CircleSpokeTable Erdos132.CircleSpokeOrders Erdos132.CircleSpokeGrid
open Erdos132.CircleSpokePhysicalRows Erdos132.CyclotomicPhysicalSpokes
open Erdos132.SplitCircle
open ComplexConjugate
open scoped Classical

/-- Every single Euclidean spoke label hits at most two old sites at a
noncentral observer, whether or not its distance is a chord of the grid. -/
theorem real_fiber {t : ℕ} (ht : 0<t) {z : ℂ} (hz : IsPrimitiveRoot z t)
    (x : ℂ) (nc : x≠0) (S : Finset (Fin t)) (d : ℝ) :
    (S.filter (fun a => dist x (z^a.val)=d)).card ≤ 2 := by
  classical
  have noncentral : (x,conj x)≠(0,0) := fun e => nc (congrArg Prod.fst e)
  apply le_trans _ (spoke_fiber_le_two ht hz (x,conj x) noncentral S ((d:ℂ)^2))
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hS,hd⟩ := Finset.mem_filter.mp hj
  have unit : ‖z^j.val‖=1 := by
    rw [norm_pow,Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one ht.ne',one_pow]
  exact Finset.mem_filter.mpr ⟨hS,by rw [euclidean_square x _ unit,hd]⟩

/-- The only inputs about additional sites are the global number of sites
and a finite list of available distances. All selected spokes and chords
are ordinary Euclidean distances in the original grid coordinates. -/
theorem impossible_from_rows
    (rows : ∀ t : ℕ, 4≤t → t≤51 → ∃ s : Row, s.order=t ∧ certified s=true ∧ s.prime.Prime ∧
      3<s.prime ∧ 0<s.order ∧ IsPrimitiveRoot (s.generator : ZMod s.prime) s.order)
    {n t : ℕ} (nlarge : 11≤n) (lo : 4≤t) (hi : t≤51)
    (tn : t≤n) {z : ℂ} (hz : IsPrimitiveRoot z t) (A : Finset (Fin t))
    (observer : A.card<n) (majority : 2*n<3*A.card)
    (x : ℂ) (nc : x≠0) (oc : ‖x‖≠1) (L : Finset ℝ) (few : L.card≤n/2)
    (chords : ∀ i∈A, ∀ j∈A, i≠j → dist (z^i.val) (z^j.val) ∈ L)
    (spokes : ∀ i∈A, dist x (z^i.val) ∈ L) : False := by
  classical
  obtain ⟨s,seq,checked,prime,large,ht,hg⟩ := rows t lo hi
  subst t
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
  have budget : (A.image f \ C).card≤n/2-s.order/2 := by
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
  have final := unnormalized s checked large ht hz hg x nc oc A B I E inject
    (fun _ he => half_mem_old s ht he) bd selected (by omega) observer majority tn budget
  omega

#print axioms Erdos132.CircleSpokeDenseCriterion.real_fiber
#print axioms Erdos132.CircleSpokeDenseCriterion.impossible_from_rows

end Erdos132.CircleSpokeDenseCriterion
