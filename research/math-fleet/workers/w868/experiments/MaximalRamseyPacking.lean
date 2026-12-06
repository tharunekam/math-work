import W868Draft.FiniteRamseyPackingStep
import Mathlib.Order.Zorn
import Mathlib.Logic.Encodable.Basic

namespace W868

open SimpleGraph

/-- The induced finite vertex set forces a triangle against every coloring of
unordered pairs. The palette consists of the first `k + 1` colors. -/
def RamseyBlock {V : Type*} (G : SimpleGraph V) (k : ℕ) (b : Finset V) : Prop :=
  ∀ c : Sym2 V → Fin (k + 1), ∃ x ∈ b, ∃ y ∈ b, ∃ z ∈ b, RamseyTriangle G c x y z

def AnticompleteBlocks {V : Type*} (G : SimpleGraph V) (b d : Finset V) : Prop :=
  ∀ x ∈ b, ∀ y ∈ d, x ≠ y ∧ ¬ G.Adj x y

def RamseyPacking {V : Type*} (G : SimpleGraph V) (k : ℕ) (P : Set (Finset V)) : Prop :=
  (∀ b ∈ P, RamseyBlock G k b) ∧ P.Pairwise (AnticompleteBlocks G)

private theorem anticomplete_swap {V : Type*} {G : SimpleGraph V} {b d : Finset V}
    (h : AnticompleteBlocks G b d) : AnticompleteBlocks G d b := by
  intro y hy x hx
  obtain ⟨ne, nonedge⟩ := h x hx y hy
  exact ⟨ne.symm, fun edge => nonedge edge.symm⟩

private def sigmaPairEmbedding {I A B : Type*} {S : I → Type*}
    (tag : I ↪ A) (item : ∀ i, S i ↪ B) : (Σ i, S i) ↪ A × B where
  toFun z := (tag z.1, item z.1 z.2)
  inj' := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have ij : i = j := tag.injective (congrArg Prod.fst h)
    subst j
    have xy : x = y := (item i).injective (congrArg Prod.snd h)
    cases xy
    rfl

private def cantorNatEmbedding : ((ℕ → Bool) × ℕ) ↪ (ℕ → Bool) where
  toFun p t := if t.unpair.1 = 0 then p.1 t.unpair.2 else decide (t.unpair.2 = p.2)
  inj' := by
    rintro ⟨a,i⟩ ⟨b,j⟩ h
    have ab : a = b := funext fun n => by
      simpa using congrFun h (Nat.pair 0 n)
    have ij : i = j := by
      simpa using congrFun h (Nat.pair 1 i)
    cases ab
    cases ij
    rfl

private noncomputable def occurrenceEmbedding {V : Type*} (P : Set (Finset V))
    (code : P ↪ (ℕ → Bool)) : (Σ b : P, ↥b.val) ↪ (ℕ → Bool) := by
  classical
  let pos (b : P) : ↥b.val ↪ ℕ :=
    ⟨fun x => (Fintype.equivFin ↥b.val x).val, fun x y h =>
      (Fintype.equivFin ↥b.val).injective (Fin.ext h)⟩
  exact (sigmaPairEmbedding code pos).trans cantorNatEmbedding

/-- A continuum-sized list of finite blocks can always be extended by another
finite Ramsey block disjoint and anticomplete to every listed block. -/
theorem new_ramsey_block {V : Type*} (G : SimpleGraph V) (free : G.CliqueFree 4)
    (hard : ¬ Erdos595.IsCountableUnionOfTriangleFree G) (k : ℕ)
    (P : Set (Finset V)) (code : P ↪ (ℕ → Bool)) :
    ∃ b : Finset V, b ∉ P ∧ RamseyBlock G k b ∧ ∀ d ∈ P, AnticompleteBlocks G b d := by
  classical
  let center (z : Σ b : P, ↥b.val) : V := z.2.val
  let R := outsideClosedNeighborhoods G center
  have residual : ¬ Erdos595.IsCountableUnionOfTriangleFree (G.induce R) :=
    outside_closed_neighborhoods_ramsey G free hard center (occurrenceEmbedding P code)
  obtain ⟨s, force⟩ := finite_ramsey_set (G.induce R) residual k
  let incl : R ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let b := s.map incl
  have block : RamseyBlock G k b := by
    intro c
    obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz,ab,ac⟩ := force (c ∘ Sym2.map incl)
    exact ⟨x.val,Finset.mem_map.mpr ⟨x,hx,rfl⟩,y.val,Finset.mem_map.mpr ⟨y,hy,rfl⟩,
      z.val,Finset.mem_map.mpr ⟨z,hz,rfl⟩,xy,xz,yz,ab,ac⟩
  have apart (d : Finset V) (hd : d ∈ P) : AnticompleteBlocks G b d := by
    intro x hx y hy
    obtain ⟨u,_,eq⟩ := Finset.mem_map.mp hx
    have h := u.property (⟨⟨d,hd⟩,⟨y,hy⟩⟩ : Σ b : P, ↥b.val)
    change u.val = x at eq
    subst x
    exact ⟨h.1, fun e => h.2 e.symm⟩
  refine ⟨b, ?_, block, apart⟩
  intro hb
  obtain ⟨x,hx,_⟩ := block (fun _ => 0)
  exact (apart b hb x hx x hx).1 rfl

/-- A maximal anticomplete family of obstructions has more than continuum
many blocks. The cardinal inequality is stated without universe lifts. -/
theorem maximal_ramsey_packing_large {V : Type*} (G : SimpleGraph V) (free : G.CliqueFree 4)
    (hard : ¬ Erdos595.IsCountableUnionOfTriangleFree G) (k : ℕ)
    {P : Set (Finset V)} (maximal : Maximal (RamseyPacking G k) P) :
    ¬ Nonempty (P ↪ (ℕ → Bool)) := by
  classical
  rintro ⟨code⟩
  obtain ⟨b,fresh,block,apart⟩ := new_ramsey_block G free hard k P code
  have enlarged : RamseyPacking G k (insert b P) := by
    constructor
    · intro d hd
      rcases hd with rfl | hd
      · exact block
      · exact maximal.prop.1 d hd
    · intro d hd t ht ne
      rcases hd with rfl | hd <;> rcases ht with rfl | ht
      · exact (ne rfl).elim
      · exact apart _ ht
      · exact anticomplete_swap (apart _ hd)
      · exact maximal.prop.2 hd ht ne
  have eq : P = insert b P := maximal.eq_of_subset enlarged (Set.subset_insert b P)
  exact fresh (eq.symm ▸ Set.mem_insert b P)

theorem exists_large_ramsey_packing {V : Type*} (G : SimpleGraph V) (free : G.CliqueFree 4)
    (hard : ¬ Erdos595.IsCountableUnionOfTriangleFree G) (k : ℕ) :
    ∃ P : Set (Finset V), RamseyPacking G k P ∧ ¬ Nonempty (P ↪ (ℕ → Bool)) := by
  classical
  obtain ⟨P, maximal⟩ : ∃ P, Maximal (RamseyPacking G k) P := by
    apply zorn_subset {P : Set (Finset V) | RamseyPacking G k P}
    intro c hc chain
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · rintro b ⟨p,hp,hb⟩
      exact (hc hp).1 b hb
    · rintro b ⟨p,hp,hb⟩ d ⟨q,hq,hd⟩ ne
      exact (chain.total hp hq).elim
        (fun inc => (hc hq).2 (inc hb) hd ne) (fun inc => (hc hp).2 hb (inc hd) ne)
  exact ⟨P,maximal.prop,maximal_ramsey_packing_large G free hard k maximal⟩

end W868

#print axioms W868.exists_large_ramsey_packing
