import RamseyCriticalNative
import RamseyPivotThreshold

namespace Erdos77Pivot

open Erdos77ExtensionRows (Table Mask size size_sum Has Monochrome Avoid threshold_of_classicalRamsey)

noncomputable def tableOfGraph {n : ℕ} (G : SimpleGraph (Fin n)) : Table := by
  classical
  exact fun i j => if hi:i<n then if hj:j<n then decide (G.Adj ⟨i,hi⟩ ⟨j,hj⟩) else false else false

private theorem clique_from_table {n k : ℕ} (G : SimpleGraph (Fin n)) (c : Bool) (hit : Has n (tableOfGraph G) c k) :
    ∃ S : Finset (Fin n),(if c then G else Gᶜ).IsNClique k S := by
  classical
  obtain ⟨s,sz,mono⟩:=hit
  let S : Finset (Fin n):=Finset.univ.filter (fun v => s v=true)
  have count : S.card=k := by
    rw [size_sum,Finset.sum_boole] at sz
    simpa [S] using sz
  let H:=if c then G else Gᶜ
  have adj {u v : Fin n} (vu : v.val<u.val) (su : s u=true) (sv : s v=true) : H.Adj u v := by
    have e:=mono u.val u.isLt v.val vu su sv
    have ne : u≠v := fun h => (Nat.ne_of_gt vu) (congrArg Fin.val h)
    cases c with
    | true =>
      change G.Adj u v
      simpa [tableOfGraph,u.isLt,v.isLt] using e
    | false =>
      change Gᶜ.Adj u v
      exact ⟨ne,by simpa [tableOfGraph,u.isLt,v.isLt] using e⟩
  refine ⟨S,?_,count⟩
  intro u hu v hv ne
  have su:s u=true := (Finset.mem_filter.mp hu).2
  have sv:s v=true := (Finset.mem_filter.mp hv).2
  have diff : u.val≠v.val := fun eq => ne (Fin.ext eq)
  rcases lt_or_gt_of_ne diff with uv|vu
  · exact (adj uv sv su).symm
  · exact adj vu su sv

/-- The threshold characterization for arbitrary finite edge tables is
exact for the pinned FormalConjectures classicalRamsey, in both directions. -/
theorem classicalRamsey_exactThreshold (k l : ℕ) : ExactThreshold k l (SimpleGraph.classicalRamsey k l) := by
  intro n
  constructor
  · rintro ⟨g,free⟩
    apply Nat.lt_of_not_ge
    intro le
    rcases threshold_of_classicalRamsey le g with red|blue
    · exact free.1 red
    · exact free.2 blue
  · intro small
    obtain ⟨G,red,blue⟩:=Erdos77Bounds.exists_ramseyFree_of_lt small
    refine ⟨tableOfGraph G,?_,?_⟩
    · intro bad
      obtain ⟨S,clique⟩:=clique_from_table G true bad
      exact red S clique
    · intro bad
      obtain ⟨S,clique⟩:=clique_from_table G false bad
      exact blue S clique

/-- Constructive superadditivity for the actual pinned Ramsey number.
The proof uses a single switched pivot edge and one new vertex. -/
theorem classicalRamsey_superadditive (a b l : ℕ) (ap : 0<a) (bp : 0<b) (two : 2≤l) :
    SimpleGraph.classicalRamsey (a+1) (l+1)+SimpleGraph.classicalRamsey (b+1) (l+1)≤
      SimpleGraph.classicalRamsey (a+b+1) (l+1) :=
  threshold_superadditive a b l _ _ _ ap bp two (classicalRamsey_exactThreshold _ _)
    (classicalRamsey_exactThreshold _ _) (classicalRamsey_exactThreshold _ _)

theorem classicalRamsey_positive_dilation (a l t : ℕ) (ap : 0<a) (two : 2≤l) (tp : 0<t) :
    t*SimpleGraph.classicalRamsey (a+1) (l+1)≤SimpleGraph.classicalRamsey (t*a+1) (l+1) :=
  positive_dilation SimpleGraph.classicalRamsey classicalRamsey_exactThreshold a l t ap two tp

end Erdos77Pivot

#print axioms Erdos77Pivot.classicalRamsey_exactThreshold
#print axioms Erdos77Pivot.classicalRamsey_superadditive
#print axioms Erdos77Pivot.classicalRamsey_positive_dilation
