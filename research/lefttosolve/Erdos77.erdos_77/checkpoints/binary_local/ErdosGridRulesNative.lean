import RamseyGridRules
import RamseyGridPacking

namespace Erdos77Rules

open Finset Erdos77Grid

noncomputable def colorOf {V : Type*} (G : SimpleGraph V) : Color V :=by
  classical
  exact fun u v=>decide (G.Adj u v)

def shade {V : Type*} (G : SimpleGraph V) (c : Bool) : SimpleGraph V := if c then G else Gᶜ

private theorem other_free {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k) (c : Bool) : (shade G c)ᶜ.CliqueFree k :=by
  cases c <;> simp [shade,red,blue]

noncomputable def points {V : Type*} (S : Finset V) {r : ℕ} (sz : S.card=r) : Fin r↪V :=
  (S.equivFinOfCardEq sz).symm.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩

theorem points_mem {V : Type*} (S : Finset V) {r : ℕ} (sz : S.card=r) (j : Fin r) :
    points S sz j∈S := ((S.equivFinOfCardEq sz).symm j).property

private theorem clique_mono {V I : Type*} (G : SimpleGraph V) (c : Bool) {r : ℕ}
    {S : Finset V} (cl : (shade G c).IsNClique r S) (p : I↪V) (inside : ∀i,p i∈S) :
    mono (colorOf G) c p :=by
  classical
  intro i j diff
  have e:=cl.isClique (inside i) (inside j) (fun eq=>diff (p.injective eq))
  cases c with
  | true =>
    change G.Adj (p i) (p j) at e
    simpa [colorOf] using e
  | false =>
    change Gᶜ.Adj (p i) (p j) at e
    simpa [colorOf] using e.2

private theorem top_embedding {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (k : ℕ) (big : 4≤k) (order : SimpleGraph.diagonalRamsey k-1≤Fintype.card V)
    (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k) (c : Bool) :
    ∃p : Fin (k-1)↪V,mono (colorOf G) c p :=by
  obtain ⟨S,hit⟩:=critical_top_clique (shade G c) k (by omega) order (other_free red blue c)
  exact ⟨points S hit.card_eq,clique_mono G c hit _ (points_mem S hit.card_eq)⟩

/-- Convert any disjoint collection of actual one-color cliques into
one embedding, using block labels as the first coordinate. -/
theorem pack_as_embedding {V : Type*} (G : SimpleGraph V) (c : Bool) {m r : ℕ}
    (F : Fin m→Finset V) (hit : ∀i,(shade G c).IsNClique r (F i))
    (apart : Pairwise (fun i j=>Disjoint (F i) (F j))) :
    ∃q : Fin m×Fin r↪V,∀i,mono (colorOf G) c (fun j=>q (i,j)) :=by
  let p (i : Fin m):=points (F i) (hit i).card_eq
  have pm (i) (j) : p i j∈F i:=points_mem _ _ j
  let q : Fin m×Fin r↪V:=⟨fun z=>p z.1 z.2,by
    rintro ⟨i,j⟩ ⟨i',j'⟩ eq
    change p i j=p i' j' at eq
    have same : i=i' :=by
      by_contra diff
      have mem:=pm i' j'
      rw [←eq] at mem
      exact (disjoint_left.mp (apart diff)) (pm i j) mem
    subst i'
    exact Prod.ext rfl ((p i).injective eq)⟩
  exact ⟨q,fun i=>clique_mono G c (hit i) (p i) (pm i)⟩

private theorem packed_embedding {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (k : ℕ) (big : 4≤k) (order : SimpleGraph.diagonalRamsey k-1≤Fintype.card V)
    (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k) (c : Bool) :
    ∃q : Fin (k-1)×Fin (k/2)↪V,∀i,mono (colorOf G) c (fun j=>q (i,j)) :=by
  obtain ⟨F,hit,apart⟩:=critical_half_packing (shade G c) k big order (other_free red blue c)
  exact pack_as_embedding G c F hit apart

theorem critical_rules_hit {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) (big : 4≤k)
    (left : SimpleGraph.diagonalRamsey k-1≤Fintype.card V)
    (right : SimpleGraph.diagonalRamsey k-1≤Fintype.card W)
    (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k) (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k)
    (f : Bool→Bool→Bool) :
    ∃c,∃e : Fin (k-1)×Fin (k/2)↪V×W,mono (gridRule (colorOf G) (colorOf H) f) c e :=by
  apply all_rules (colorOf G) (colorOf H) (k-1) (k/2)
    (top_embedding G k big left gr gb) (top_embedding H k big right hr hb) _
    (packed_embedding G k big left gr gb) (packed_embedding H k big right hr hb) f
  intro c
  obtain ⟨F,hit,_⟩:=critical_half_packing (shade H c) k big right (other_free hr hb c)
  let i : Fin (k-1):=⟨0,by omega⟩
  exact ⟨points (F i) (hit i).card_eq,clique_mono H c (hit i) _ (points_mem (F i) _)⟩

private theorem color_symm {V : Type*} (G : SimpleGraph V) (u v : V) :
    colorOf G u v=colorOf G v u :=by
  classical
  by_cases e:G.Adj u v
  · simp [colorOf,e,e.symm]
  · have e':¬G.Adj v u:=fun p=>e p.symm
    simp [colorOf,e,e']

private theorem grid_symm {V W : Type*} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (f : Bool→Bool→Bool) (x y : V×W) :
    gridRule (colorOf G) (colorOf H) f x y=gridRule (colorOf G) (colorOf H) f y x :=by
  unfold gridRule
  by_cases a:x.1=y.1
  · rw [if_pos a,if_pos a.symm];exact color_symm H _ _
  · rw [if_neg a,if_neg (Ne.symm a)]
    by_cases b:x.2=y.2
    · rw [if_pos b,if_pos b.symm];exact color_symm G _ _
    · rw [if_neg b,if_neg (Ne.symm b),color_symm G x.1 y.1,color_symm H x.2 y.2]

noncomputable def gridGraph {V W : Type*} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (f : Bool→Bool→Bool) : SimpleGraph (V×W) where
  Adj x y:=x≠y ∧ gridRule (colorOf G) (colorOf H) f x y=true
  symm := by
    intro x y edge
    exact ⟨edge.1.symm,(grid_symm G H f y x).trans edge.2⟩
  loopless := fun _ edge=>edge.1 rfl

/-- All 16 componentwise Boolean color rules force an actual monochromatic
clique of quadratic size on the product of two Ramsey-critical factors. -/
theorem critical_grid_rule_clique {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) (big : 4≤k)
    (left : SimpleGraph.diagonalRamsey k-1≤Fintype.card V)
    (right : SimpleGraph.diagonalRamsey k-1≤Fintype.card W)
    (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k) (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k)
    (f : Bool→Bool→Bool) :
    ∃S : Finset (V×W),(gridGraph G H f).IsNClique ((k-1)*(k/2)) S ∨
      (gridGraph G H f)ᶜ.IsNClique ((k-1)*(k/2)) S :=by
  classical
  obtain ⟨c,e,good⟩:=critical_rules_hit G H k big left right gr gb hr hb f
  let S:=univ.map e
  have sz:S.card=(k-1)*(k/2):=by simp [S]
  have same {u v : V×W} (hu:u∈S) (hv:v∈S) (ne:u≠v) :
      gridRule (colorOf G) (colorOf H) f u v=c :=by
    obtain ⟨i,_,rfl⟩:=mem_map.mp hu
    obtain ⟨j,_,rfl⟩:=mem_map.mp hv
    exact good i j (fun eq=>ne (congrArg e eq))
  refine ⟨S,?_⟩
  cases c with
  | true => exact Or.inl ⟨fun _ hu _ hv ne=>⟨ne,same hu hv ne⟩,sz⟩
  | false =>
    right
    refine ⟨?_,sz⟩
    intro u hu v hv ne
    refine ⟨ne,?_⟩
    intro edge
    have redEdge : gridRule (colorOf G) (colorOf H) f u v=true:=edge.2
    have blueEdge:=same hu hv ne
    rw [blueEdge] at redEdge
    contradiction

end Erdos77Rules

#print axioms Erdos77Rules.pack_as_embedding
#print axioms Erdos77Rules.points_mem
#print axioms Erdos77Rules.critical_rules_hit
#print axioms Erdos77Rules.gridGraph
#print axioms Erdos77Rules.critical_grid_rule_clique
