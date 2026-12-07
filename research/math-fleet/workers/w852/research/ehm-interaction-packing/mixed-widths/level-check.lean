import Mathlib

namespace OrdinalRay

universe u

def HasRay {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ f : ℕ → V, Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n + 1))

end OrdinalRay

#print axioms OrdinalRay.HasRay

namespace OrdinalRay

open Cardinal Set SimpleGraph
open scoped Cardinal

/-- The interaction graph for a family of rows with individually prescribed vertex types. -/
def dependentRowInteraction {I : Type} {V : I → Type} (G : SimpleGraph (Sigma V)) :
    SimpleGraph I where
  Adj i j := i ≠ j ∧ ∃ x : V i, ∃ y : V j, G.Adj ⟨i,x⟩ ⟨j,y⟩
  symm := ⟨fun _ _ ⟨ne,x,y,h⟩ => ⟨ne.symm,y,x,h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩


end OrdinalRay


namespace OrdinalRay

open Set SimpleGraph Cardinal
open scoped Cardinal

/-- Extending a graph by isolated vertices preserves raylessness. -/
theorem rayless_map_embedding {X Y : Type} (e : X ↪ Y) (G : SimpleGraph X)
    (rayless : ¬ HasRay G) : ¬ HasRay (G.map e) := by
  classical
  rintro ⟨p, inj, step⟩
  have lift (n : ℕ) : ∃ x, e x = p n := by
    obtain ⟨x, _, _, hx, _⟩ := (SimpleGraph.map_adj e G _ _).mp (step n)
    exact ⟨x, hx⟩
  choose q hq using lift
  refine rayless ⟨q, fun i j eq => inj ((hq i).symm.trans ((congrArg e eq).trans (hq j))), ?_⟩
  intro n
  obtain ⟨x, y, edge, hx, hy⟩ := (SimpleGraph.map_adj e G _ _).mp (step n)
  rwa [← e.injective (hx.trans (hq n).symm), ← e.injective (hy.trans (hq (n + 1)).symm)]


end OrdinalRay


namespace OrdinalRay

open Set Cardinal SimpleGraph
open scoped Cardinal

/-- Vertices carry levels. Within a level every edge meets a row centered
at that level, and only the requested crossing edges are introduced. -/
def rowLevelGraph {I L : Type} (center : I → L) (slots : I → Set L) (H : SimpleGraph I) :
    SimpleGraph (Σ i, slots i) where
  Adj z w := z.2.val = w.2.val ∧
    (center z.1 = z.2.val ∨ center w.1 = w.2.val) ∧ H.Adj z.1 w.1
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.ne rfl⟩

/-- Finitely many centers at each level preclude rays, even when the set of
levels and every individual row are arbitrarily large. -/
theorem row_level_graph_rayless {I L : Type} (center : I → L) (slots : I → Set L)
    (few : ∀ l, {i | center i = l}.Finite) (H : SimpleGraph I) :
    ¬ HasRay (rowLevelGraph center slots H) := by
  classical
  rintro ⟨p, inj, step⟩
  let l := (p 0).2.val
  have level (n : ℕ) : (p n).2.val = l := by
    induction n with
    | zero => rfl
    | succ n ih => exact (step n).1.symm.trans ih
  have pick (n : ℕ) : ∃ d : Fin 2, center (p (2*n+d.val)).1 = l := by
    rcases (step (2*n)).2.1 with h | h
    · exact ⟨0,by simpa using h.trans (level (2*n))⟩
    · exact ⟨1,h.trans (level (2*n+1))⟩
  choose d good using pick
  let t (n : ℕ) := 2*n+(d n).val
  let c (n : ℕ) : {i | center i = l} := ⟨(p (t n)).1,good n⟩
  have unique {z w : Σ i, slots i} (ij : z.1 = w.1) (eq : z.2.val = w.2.val) : z = w := by
    rcases z with ⟨i,x⟩
    rcases w with ⟨j,y⟩
    change i = j at ij
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext eq)
  have distinct : Function.Injective c := by
    intro n m h
    have eq := inj (unique (congrArg Subtype.val h) ((level (t n)).trans (level (t m)).symm))
    have nlt := (d n).isLt
    have mlt := (d m).isLt
    dsimp only [t] at eq
    omega
  have large : ℵ₀ ≤ #({i | center i = l} : Set I) := by
    simpa using Cardinal.mk_le_of_injective distinct
  exact (Cardinal.lt_aleph0_iff_set_finite.mpr (few l)).not_ge large

/-- A sparse family of centers and enough slots for the opposite endpoint of
each required edge realize a crossing graph on exactly the prescribed rows. -/
theorem realize_by_row_levels {I L : Type} {V : I → Type} (H : SimpleGraph I)
    (center : I → L) (slots : I → Set L) (own : ∀ i, center i ∈ slots i)
    (few : ∀ l, {i | center i = l}.Finite) (size : ∀ i, #(slots i) ≤ #(V i))
    (cover : ∀ i j, H.Adj i j → center j ∈ slots i ∨ center i ∈ slots j) :
    ∃ G : SimpleGraph (Sigma V), ¬ HasRay G ∧ dependentRowInteraction G = H := by
  classical
  let e (i : I) : slots i ↪ V i := Classical.choice ((Cardinal.le_def _ _).mp (size i))
  let f : (Σ i, slots i) ↪ Sigma V := ⟨fun z => ⟨z.1,e z.1 z.2⟩,by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    have ij : i = j := congrArg Sigma.fst eq
    subst j
    exact congrArg (Sigma.mk i) ((e i).injective (eq_of_heq (Sigma.mk.inj eq).2))⟩
  let K := rowLevelGraph center slots H
  let G := K.map f
  have one {i j : I} (edge : H.Adj i j) (hit : center j ∈ slots i) :
      (dependentRowInteraction G).Adj i j := by
    let x : slots i := ⟨center j,hit⟩
    let y : slots j := ⟨center j,own j⟩
    refine ⟨edge.ne,e i x,e j y,(SimpleGraph.map_adj f K _ _).mpr ?_⟩
    exact ⟨⟨i,x⟩,⟨j,y⟩,⟨rfl,Or.inr rfl,edge⟩,rfl,rfl⟩
  refine ⟨G,rayless_map_embedding f K (row_level_graph_rayless center slots few H),?_⟩
  ext i j
  constructor
  · rintro ⟨_,x,y,edge⟩
    obtain ⟨z,w,adj,hz,hw⟩ := (SimpleGraph.map_adj f K _ _).mp edge
    have iz : z.1 = i := congrArg Sigma.fst hz
    have jw : w.1 = j := congrArg Sigma.fst hw
    exact iz ▸ jw ▸ adj.2.2
  · intro edge
    exact (cover i j edge).elim (one edge) (fun h => (one edge.symm h).symm)

end OrdinalRay

#print axioms OrdinalRay.rowLevelGraph
#print axioms OrdinalRay.row_level_graph_rayless
#print axioms OrdinalRay.realize_by_row_levels

#eval Lean.versionString
