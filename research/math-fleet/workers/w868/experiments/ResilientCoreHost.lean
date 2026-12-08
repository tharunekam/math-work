import W868Draft.CountableHKSeed
import W868Draft.EarlierColouring
import W868Draft.FullChromaticLayers

/-! # Resilient cores surviving finite triangle-free layer deletions -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

namespace W868.CountableHK
open SimpleGraph W868.TracePrecolouring W868.InfinitePaletteCore

theorem finite_escape {A : Type} (G : SimpleGraph A) (hard : Escapes G)
    (n : ℕ) (L : Fin n → SimpleGraph A) (free : ∀ i, (L i).CliqueFree 3) :
    ∃ x y, G.Adj x y ∧ ∀ i, ¬ (L i).Adj x y := by
  classical
  by_contra no
  have covers (x y : A) (xy : G.Adj x y) : ∃ i, (L i).Adj x y := by
    by_contra! outside
    exact no ⟨x,y,xy,outside⟩
  let choices (x y : A) := Finset.univ.filter (fun i : Fin n => (L i).Adj x y)
  let pick (s : Finset (Fin n)) := if h : s.Nonempty then (s.min' h).val else 0
  let c (x y : A) := pick (choices x y)
  have info (x y : A) (xy : G.Adj x y) : ∃ i : Fin n, c x y = i.val ∧ (L i).Adj x y := by
    obtain ⟨i,h⟩ := covers x y xy
    have someChoice : (choices x y).Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
    refine ⟨_, ?_, (Finset.mem_filter.mp ((choices x y).min'_mem someChoice)).2⟩
    simp only [c, pick, dif_pos someChoice]
  have good : Good G c := by
    constructor
    · intro x y
      apply congrArg pick
      ext i
      exact (by simp [choices, (L i).adj_comm x y])
    · intro x y z k xy xz yz u v w
      obtain ⟨i,hi,ab⟩ := info x y xy
      obtain ⟨j,hj,ac⟩ := info x z xz
      obtain ⟨l,hl,bc⟩ := info y z yz
      have ij : i = j := Fin.ext (by omega)
      have il : i = l := Fin.ext (by omega)
      subst j l
      exact (SimpleGraph.is3Clique_triple_iff.mpr ⟨ab,ac,bc⟩).not_cliqueFree (free i)
  obtain ⟨x,y,xy,miss⟩ := hard c good (Finset.range n)
  obtain ⟨i,eq,_⟩ := info x y xy
  exact miss (Finset.mem_range.mpr (eq ▸ i.isLt))

/-- Restrict to the indicated vertex set and remove all edges in the listed layers. -/
def remaining {X : Type} (H : SimpleGraph X) (S : Set X) {n : ℕ} (L : Fin n → SimpleGraph X) :
    SimpleGraph S where
  Adj x y := H.Adj x.val y.val ∧ ∀ i, ¬ (L i).Adj x.val y.val
  symm := ⟨fun _ _ h => ⟨h.1.symm,fun i hi => h.2 i hi.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private theorem no_countable_after_deletion {A X : Type} (G : SimpleGraph A) (hard : Escapes G)
    (H : SimpleGraph X) {S : Set X} (arrow : Arrow (Contains G H) ℕ S)
    (n : ℕ) (L : Fin n → SimpleGraph X) (free : ∀ i, (L i).CliqueFree 3) :
    ¬ Nonempty ((remaining H S L).Coloring ℕ) := by
  classical
  rintro ⟨col⟩
  let paint (x : X) := if h : x ∈ S then col ⟨x,h⟩ else 0
  obtain ⟨k,e,mem,adj⟩ := arrow paint
  let T (i : Fin n) := (L i).comap e
  have clean (i : Fin n) : (T i).CliqueFree 3 :=
    (free i).comap (SimpleGraph.Embedding.comap e (L i)).isContained
  obtain ⟨a,b,ab,miss⟩ := finite_escape G hard n T clean
  let x : S := ⟨e a,(mem a).1⟩
  let y : S := ⟨e b,(mem b).1⟩
  have edge : (remaining H S L).Adj x y := ⟨(adj a b).2 ab,miss⟩
  have ca : col x = k := by simpa only [paint, dif_pos (mem a).1] using (mem a).2
  have cb : col y = k := by simpa only [paint, dif_pos (mem b).1] using (mem b).2
  exact col.map_rel' edge (ca.trans cb.symm)

private theorem public_cover {X : Type} (H : SimpleGraph X) {d : X → X → ℕ}
    (ok : Good H d) : Erdos595.IsCountableUnionOfTriangleFree H := by
  classical
  let L (i : ℕ) : SimpleGraph X := {
    Adj := fun x y => H.Adj x y ∧ d x y = i
    symm := ⟨fun x y h => ⟨h.1.symm,(ok.sym y x).trans h.2⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  apply (W868.FullChromaticLayers.official_cover H).1
  refine ⟨L,?_,?_⟩
  · intro i t clique
    obtain ⟨x,y,z,xy,xz,yz,_⟩ := SimpleGraph.is3Clique_iff.mp clique
    exact ok.noTri x y z i xy.1 xz.1 yz.1 xy.2 xz.2 yz.2
  · intro x y
    exact ⟨fun xy => ⟨d x y,xy,rfl⟩, fun ⟨_,h⟩ => h.1⟩

/-- An unconditional countably covered K4-free graph, colourable by aleph one,
whose maximum internal infinite-spectrum core survives every finite deletion
of triangle-free layers with uncountable vertex chromatic number. -/
theorem countably_covered_resilient_core :
    ∃ (X : Type) (H : SimpleGraph X),
      H.CliqueFree 4 ∧ Erdos595.IsCountableUnionOfTriangleFree H ∧
      Nonempty (H.Coloring (Order.succ Cardinal.aleph0.{0}).ord.ToType) ∧
      ∀ c : X → X → ℕ, Good H c →
        InfiniteInside H c (core H c) ∧
        ∀ (n : ℕ) (L : Fin n → SimpleGraph X), (∀ i, (L i).CliqueFree 3) →
          ¬ Nonempty ((remaining H (core H c) L).Coloring ℕ) := by
  obtain ⟨A,_,G,X,H,_,hard,clean,⟨d,cover⟩,back,stable⟩ := unconditional_core_host
  obtain ⟨E,order,wf,lev,diff,count⟩ := back
  let : LinearOrder E := order
  let : WellFoundedLT E := wf
  refine ⟨X,H,clean,public_cover H cover,?_,?_⟩
  · exact W868.EarlierColouring.aleph_one_of_countable_earlier H lev diff count
  · intro c safe
    obtain ⟨inside,arrow⟩ := stable c safe
    exact ⟨inside, no_countable_after_deletion G hard H arrow⟩

end W868.CountableHK
#print axioms W868.CountableHK.countably_covered_resilient_core
