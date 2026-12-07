import ChargedCircleShell

namespace PinnedPencils.ArcIncidence
open Finset
open scoped Classical

/-- Each hit in excess of one has another hit at an equal or smaller radius.
Charge it to the larger shell. The angular count works for every centre subset
and every palette of upper-ranked actual Euclidean distances. -/
theorem upper_palette_excess (A W : Finset Point) (wa : W⊆A) (P : Finset ℝ) (K : ℕ)
    (rank : P⊆top K (lengthSpectrum A)) :
    (∑x∈A,((W.filter (fun w=>dist x w∈P)).card-1)) ≤
      P.card*(2*(2*(K-1)+1))*W.card := by
  classical
  let rows (w : Point) := P.biUnion (charged A W P w)
  let hit (x : Point) := W.filter (fun w=>dist x w∈P)
  let count := 2*(2*(K-1)+1)
  have pay (x : Point) (hx : x∈A) :
      (hit x).card-1≤(W.filter (fun w=>x∈rows w)).card := by
    by_cases nonempty : (hit x).Nonempty
    · obtain ⟨v,hv,smallest⟩ := Finset.exists_min_image (hit x) (dist x) nonempty
      have map : (hit x).erase v⊆W.filter (fun w=>x∈rows w) := by
        intro w hw
        obtain ⟨ne,member⟩ := mem_erase.mp hw
        obtain ⟨wW,rP⟩ := mem_filter.mp member
        obtain ⟨vW,sP⟩ := mem_filter.mp hv
        refine mem_filter.mpr ⟨wW,mem_biUnion.mpr ⟨dist x w,rP,?_⟩⟩
        exact mem_filter.mpr ⟨hx,rfl,v,vW,Ne.symm ne,sP,smallest w member⟩
      simpa only [card_erase_of_mem hv] using card_le_card map
    · rw [Finset.not_nonempty_iff_eq_empty.mp nonempty]
      simp
  have column (w : Point) :
      (A.filter (fun x=>x∈rows w)).card≤P.card*count := by
    have sub : A.filter (fun x=>x∈rows w)⊆rows w := fun _ hx=>(mem_filter.mp hx).2
    calc
      _≤(rows w).card := card_le_card sub
      _≤∑r∈P,(charged A W P w r).card := card_biUnion_le
      _≤∑_r∈P,count := sum_le_sum (fun r _=>charged_card A W wa P K rank w r)
      _=_ := by simp
  calc
    _≤∑x∈A,(W.filter (fun w=>x∈rows w)).card := sum_le_sum pay
    _=∑x∈A,∑w∈W,if x∈rows w then (1:ℕ) else 0 :=
      sum_congr rfl (fun x _=>(sum_boole _ _).symm)
    _=∑w∈W,∑x∈A,if x∈rows w then (1:ℕ) else 0 := sum_comm
    _=∑w∈W,(A.filter (fun x=>x∈rows w)).card := sum_congr rfl (fun w _=>sum_boole _ _)
    _≤∑_w∈W,P.card*count := sum_le_sum (fun w _=>column w)
    _=_ := by simp [count,Nat.mul_comm]

theorem two_upper_centre_cost (A W : Finset Point) (wa : W⊆A) (K : ℕ) (pos : 0<K)
    {d e : ℝ} (ne : d≠e) (dA : d∈top K (lengthSpectrum A)) (eA : e∈top K (lengthSpectrum A)) :
    (∑x∈A,(W.filter (fun w=>dist x w∈({d,e}:Finset ℝ))).card) ≤
      A.card+(8*K-4)*W.card := by
  classical
  let P : Finset ℝ := {d,e}
  have sub : P⊆top K (lengthSpectrum A) := by
    intro r hr
    rcases mem_insert.mp hr with eq|mem
    · simpa [eq] using dA
    · simpa [mem_singleton.mp mem] using eA
  let degree (x : Point) := (W.filter (fun w=>dist x w∈P)).card
  have h := upper_palette_excess A W wa P K sub
  have sz : P.card=2 := card_pair ne
  have coef : 2*(2*(2*(K-1)+1))=8*K-4 := by omega
  rw [sz,coef] at h
  have p : (∑x∈A,degree x)≤A.card+∑x∈A,(degree x-1) := by
    calc
      _≤∑x∈A,(1+(degree x-1)) := sum_le_sum (fun x _=>by omega)
      _=_ := by rw [sum_add_distrib]; simp
  exact p.trans (Nat.add_le_add_left h _)

end PinnedPencils.ArcIncidence
#print axioms PinnedPencils.ArcIncidence.upper_palette_excess
#print axioms PinnedPencils.ArcIncidence.two_upper_centre_cost
