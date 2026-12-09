import TwelveCompactChart

namespace Erdos132.TwelveCloud
open Finset
open Erdos132.SevenPinGeometry (Cloud CompactPairRoot)
open Erdos132.CompactObservers (attachments Observed result_of_observed rare walk)

def Match.key {A w} {c : Cloud A w} {q : Drawing A} (m : Match c q) (j : Fin 5) := c.raw (m.extra j)

private theorem prior {j i : Fin 5} (atPrior : i∈previous j) : i<j :=
  of_decide_eq_true (List.mem_filter.mp atPrior).2

theorem Match.attach {A w} {c : Cloud A w} {q : Drawing A} (m : Match c q) (g : CompactPairRoot w)
    (large : 11≤A.card) (j : Fin 5) (ls : List (Fin 5)) (lower : ∀i∈ls,i<j) :
    attachments g.graph (m.key j) (ls.map m.key)=some (ls.map (fun i=>(q.label (outside i) (outside j)).val)) := by
  induction ls with
  | nil => rfl
  | cons a xs ih =>
    have first:=m.join g large a j (lower a (List.Mem.head _))
    have later:=ih (fun i hi=>lower i (List.mem_cons_of_mem _ hi))
    change (do
      let h ← g.graph.edge (m.key a) (m.key j)
      let tail ← attachments g.graph (m.key j) (xs.map m.key)
      return h::tail)=_
    change g.graph.edge (m.key a) (m.key j)=_ at first
    rw [first,later]
    rfl

theorem Match.advance {A w} {c : Cloud A w} {q : Drawing A} (m : Match c q) (g : CompactPairRoot w)
    (large : 11≤A.card) (j : Fin 5) {k : Nat} {mass final : List Nat}
    (child : Observed g.graph k ((previous j).map m.key++[m.key j]) (mass++q.hues (window j)) final) :
    Observed g.graph (k+1) ((previous j).map m.key) mass final := by
  apply Observed.step (s:=m.key j) (hs:=q.hues (joinPairs j))
  · rw [Match.key]
    exact g.cloud_star c large (m.outsideA j)
  · apply List.all_eq_true.mpr
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    exact decide_eq_true (m.sorted (prior hi))
  · have attached:=m.attach g large j (previous j) (fun _ hi=>prior hi)
    simpa only [Drawing.hues,joinPairs,List.map_map,Function.comp_def] using attached
  · rw [m.spokes]
    simpa only [Drawing.hues,window,List.map_append,List.append_assoc] using child

theorem Match.path {A w} {c : Cloud A w} {q : Drawing A} (m : Match c q) (g : CompactPairRoot w)
    (large : 11≤A.card) : Observed g.graph 5 [] g.graph.base (q.hues edges) := by
  rw [m.base g]
  apply m.advance g large 0
  apply m.advance g large 1
  apply m.advance g large 2
  apply m.advance g large 3
  apply m.advance g large 4
  have final : q.hues basePairs++q.hues (window 0)++q.hues (window 1)++q.hues (window 2)++
      q.hues (window 3)++q.hues (window 4)=q.hues edges := by
    simp only [edges,Drawing.hues,List.map_append]
  rw [final]
  exact Observed.stop _ _

theorem from_raw {A w} (c : Cloud A w) (g : CompactPairRoot w) (size : A.card=12)
    (few : (Erdos132.ScarceColourCover.spectrum c.pins).card≤4)
    (cert : walk g.graph (rare 12) 5 [] g.graph.base=true) :
    2≤(OMA.S_erdos_132.rareDistances A).card := by
  obtain ⟨q,⟨m⟩⟩:=sorted_chart c size few
  exact q.rare_of_hues size (of_decide_eq_true (result_of_observed (m.path g (by omega)) cert))

end Erdos132.TwelveCloud
#print axioms Erdos132.TwelveCloud.Match.path
#print axioms Erdos132.TwelveCloud.from_raw
