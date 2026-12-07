import NineRootNormalization
import NineMarkedEligibility
import FiveRejectionGeometry

namespace Erdos132.NineRootNormalization

open Erdos132.PlanarGram Erdos132.PatternRestriction Erdos132.Coverage Erdos132.Coverage.Catalogue
open Erdos132.NinePhysicalFrame Erdos132.MarkedFourRoots Erdos132.FiveColourRejection
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def resize {sourceN targetN n m code word : Nat} (h : sourceN=n) (q : targetN=m)
    (e : Embedding (packed sourceN code) (board targetN word)) : Embedding (packed n code) (board m word) := by
  cases h
  cases q
  exact e

private theorem resize_hues {sourceN targetN n m code word : Nat} (h : sourceN=n) (q : targetN=m)
    (e : Embedding (packed sourceN code) (board targetN word)) :
    (resize h q e).colour=e.colour := by cases h; cases q; rfl

private theorem high_sizes : high.all (fun r => r.original.old==6)=true := by decide +kernel
private theorem low_sizes : matching.all (fun r => r.original.old==5)=true := by decide +kernel
private theorem seven_sites : ∀t : Fin 36, sites (idx7 t)=7 := by decide +kernel
private theorem six_sites : ∀t : Fin 111, sites (idx6 t)=6 := by decide +kernel

/-- A listed root carries an actual five-colour embedding, identifies the
two exceptional colours and has exactly the same physical vertex set. -/
theorem listed {m : Nat} {A K : Finset Plane} {p : Fin 9 ≃ A} {d : Colouring 9 5}
    {red blue : Fin 5} {j : Id} (f : Frame (m:=m) A K p d red j) (r : Root)
    (original : r.original.source=j.val) (order : sites j=m) (printed : r.original.old+1=m)
    (checked : chartOK r=true) (mark : f.e.colour r.mark=blue) :
    ∃ e : Embedding (board m r.original.word) d,
      e.colour 3=blue ∧ e.colour 4=red ∧ (∀i : Fin 9,(p i).val∈K ↔ ∃a,e.site a=i) := by
  have small : r.original.source<5525 := original.symm ▸ j.isLt
  have same : (⟨r.original.source,small⟩ : Id)=j := Fin.ext original
  simp only [chartOK,dif_pos small,decide_eq_true_eq,same] at checked
  obtain ⟨witness,blue3,range⟩ := checked
  let t := physicalEmbedding r.original j witness
  let fixed := resize order printed t
  have palette : fixed.colour=t.colour := resize_hues order printed t
  obtain ⟨e,onSites,_,h3,h4⟩ := reframe fixed f.e
    (by intro z; rw [palette]; exact range z) red f.omit r.mark
    (by rw [palette]; exact blue3)
  refine ⟨e,h3.trans mark,h4,?_⟩
  intro i
  rw [f.siteRange]
  constructor
  · rintro ⟨a,eq⟩
    exact ⟨fixed.site a,(onSites a).trans eq⟩
  · rintro ⟨a,eq⟩
    obtain ⟨z,hit⟩ := Finite.surjective_of_injective fixed.site.injective a
    exact ⟨z,(onSites z).symm.trans ((congrArg e.site hit).trans eq)⟩

private theorem seven_listed {A K : Finset Plane} {p : Fin 9 ≃ A} {d : Colouring 9 5}
    {red blue : Fin 5} {j : Id} (f : Frame (m:=7) A K p d red j) (a : Fin 4)
    (mark : f.e.colour a=blue) (lo : 5471≤j.val) (hi : j.val≤5506) (keyMem : (j.val,a.val)∈highIDs) :
    ∃r∈high,∃ e : Embedding (board 7 r.original.word) d,e.colour 3=blue ∧ e.colour 4=red ∧
      ∀i : Fin 9,(p i).val∈K ↔ ∃b,e.site b=i := by
  rw [←high_keys] at keyMem
  obtain ⟨r,mem,eq⟩ := List.mem_map.mp keyMem
  have name : r.original.source=j.val := congrArg Prod.fst eq
  have colour : r.mark=a := Fin.ext (congrArg Prod.snd eq)
  let t : Fin 36 := ⟨j.val-5471,by omega⟩
  have ident : idx7 t=j := Fin.ext (by change 5471+(j.val-5471)=j.val; omega)
  have rs := beq_iff_eq.mp (List.all_eq_true.mp high_sizes r mem)
  exact ⟨r,mem,listed f r name (ident ▸ seven_sites t) (by omega)
      (List.all_eq_true.mp high_charts r mem) (colour.symm ▸ mark)⟩

private theorem swap_one : colour 486395572983496704 (1:Fin 4)=3 := by decide +kernel

theorem seven {A K : Finset Plane} {p : Fin 9 ≃ A} {d : Colouring 9 5}
    {red blue : Fin 5} {j : Id} (f : Frame (m:=7) A K p d red j) (a : Fin 4)
    (mark : f.e.colour a=blue) (lo : 5471≤j.val) (hi : j.val≤5506)
    (few : NineSharpReduction.count 7 j a≤5) (iso : ∃i,∀k,i≠k → label (packed 7 (codes j)) i k≠a) :
    ∃r∈high,∃ e : Embedding (board 7 r.original.word) d,e.colour 3=blue ∧ e.colour 4=red ∧
      ∀i : Fin 9,(p i).val∈K ↔ ∃b,e.site b=i := by
  rcases NineMarkedEligibility.seven j lo hi a few iso with present|exception
  · exact seven_listed f a mark lo hi present
  · have jid : j=5493 := Fin.ext (congrArg Prod.fst exception)
    have cid : a=3 := Fin.ext (congrArg Prod.snd exception)
    subst j
    subst a
    let g := embeddingOfValid symmetry
    let f' := precompose f g
    have active : f'.e.colour 1=blue := by
      change f.e.colour (colour 486395572983496704 1)=blue
      rw [swap_one,mark]
    exact seven_listed f' 1 active (by decide) (by decide) target_mark

theorem six {A K : Finset Plane} {p : Fin 9 ≃ A} {d : Colouring 9 5}
    {red blue : Fin 5} {j : Id} (f : Frame (m:=6) A K p d red j) (a : Fin 4)
    (mark : f.e.colour a=blue) (lo : 5359≤j.val) (hi : j.val≤5469)
    (few : NineSharpReduction.count 6 j a≤1) :
    ∃r∈matching,∃ e : Embedding (board 6 r.original.word) d,e.colour 3=blue ∧ e.colour 4=red ∧
      ∀i : Fin 9,(p i).val∈K ↔ ∃b,e.site b=i := by
  have keyMem := NineMarkedEligibility.six j lo hi a few
  rw [←matching_keys] at keyMem
  obtain ⟨r,mem,eq⟩ := List.mem_map.mp keyMem
  have name : r.original.source=j.val := congrArg Prod.fst eq
  have colour : r.mark=a := Fin.ext (congrArg Prod.snd eq)
  let t : Fin 111 := ⟨j.val-5359,by omega⟩
  have ident : idx6 t=j := Fin.ext (by change 5359+(j.val-5359)=j.val; omega)
  have rs := beq_iff_eq.mp (List.all_eq_true.mp low_sizes r mem)
  exact ⟨r,mem,listed f r name (ident ▸ six_sites t) (by omega)
      (List.all_eq_true.mp matching_charts r mem) (colour ▸ mark)⟩

end Erdos132.NineRootNormalization
#print axioms Erdos132.NineRootNormalization.listed
#print axioms Erdos132.NineRootNormalization.seven
#print axioms Erdos132.NineRootNormalization.six
