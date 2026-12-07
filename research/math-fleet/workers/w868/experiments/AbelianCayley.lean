import W868Draft.AbelianRoot
import FormalConjectures.ErdosProblems.«595»

namespace W868.AbelianRoot

open SimpleGraph

/-- The free Cayley graph of exponent four. -/
def lift {V : Type*} (G : SimpleGraph V) : SimpleGraph (Group V) where
  Adj x y := ∃ a b, G.Adj a b ∧ x - y = root a b
  symm := ⟨by
    rintro x y ⟨a,b,e,h⟩
    refine ⟨b,a,e.symm,?_⟩
    unfold root at h ⊢
    linear_combination (norm := abel) -h⟩
  loopless := ⟨by
    rintro x ⟨a,b,e,h⟩
    exact e.ne (point_injective (sub_eq_zero.mp (by simpa [root] using h.symm)))⟩

theorem point_adj {V : Type*} (G : SimpleGraph V) (x y : V) :
    (lift G).Adj (point x) (point y) ↔ G.Adj x y := by
  constructor
  · intro h
    have xy : x ≠ y := fun eq => h.ne (congrArg point eq)
    obtain ⟨a,b,e,k⟩ := h
    obtain ⟨rfl,rfl⟩ := root_unique xy e.ne k
    exact e
  · exact fun h => ⟨x,y,h,rfl⟩

/-- The two roots incident to a common lifted vertex must share an endpoint
whenever their other ends are adjacent. The two remaining indices are adjacent in G. -/
private theorem link {V : Type*} {G : SimpleGraph V} {x y z : Group V} {a b c d : V}
    (ab : G.Adj a b) (cd : G.Adj c d) (hy : y - x = root a b)
    (hz : z - x = root c d) (yz : (lift G).Adj y z) :
    (a = c ∧ G.Adj b d) ∨ (b = d ∧ G.Adj a c) := by
  obtain ⟨i,j,ij,hi⟩ := yz
  have eq : root a b - root c d = root i j := by rw [←hy,←hz,←hi]; abel
  rcases root_difference ab.ne cd.ne ij.ne eq with ⟨ac,id,jb⟩ | ⟨bd,ia,jc⟩
  · exact Or.inl ⟨ac, jb ▸ id ▸ ij.symm⟩
  · exact Or.inr ⟨bd, ia ▸ jc ▸ ij⟩

theorem triangle_free {V : Type*} (G : SimpleGraph V) (free : G.CliqueFree 3) :
    (lift G).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨x,y,z,xy,xz,yz,_⟩ := is3Clique_iff.mp hs
  obtain ⟨a,b,ab,hb⟩ := xy.symm
  obtain ⟨c,d,cd,hd⟩ := xz.symm
  rcases link ab cd hb hd yz with ⟨rfl,bd⟩ | ⟨rfl,ac⟩
  · exact free {a,b,d} (is3Clique_triple_iff.mpr ⟨ab,cd,bd⟩)
  · exact free {a,c,b} (is3Clique_triple_iff.mpr ⟨ac,ab,cd⟩)

private theorem forbidden_four {V : Type*} {G : SimpleGraph V} (free : G.CliqueFree 4)
    (a b c d : V) (ab : G.Adj a b) (ac : G.Adj a c) (ad : G.Adj a d)
    (bc : G.Adj b c) (bd : G.Adj b d) (cd : G.Adj c d) : False := by
  let f : Fin 4 → V := ![a,b,c,d]
  have adjacent (i j : Fin 4) (h : i ≠ j) : G.Adj (f i) (f j) := by
    fin_cases i <;> fin_cases j <;> simp_all [f, SimpleGraph.adj_comm]
  let hom : completeGraph (Fin 4) →g G := ⟨f, fun h => adjacent _ _ h⟩
  have inj : Function.Injective f := fun i j eq => Classical.byContradiction (fun ne => (adjacent i j ne).ne eq)
  exact ((not_cliqueFree_iff_top_isContained 4).mpr ⟨hom.toCopy inj⟩) free

theorem four_free {V : Type*} (G : SimpleGraph V) (free : G.CliqueFree 4) :
    (lift G).CliqueFree 4 := by
  by_contra bad
  obtain ⟨f⟩ := (not_cliqueFree_iff_top_isContained 4).mp bad
  have adj (i j : Fin 4) (h : i ≠ j) : (lift G).Adj (f i) (f j) := f.toHom.map_adj h
  obtain ⟨a,b,ab,hb⟩ := adj 1 0 (by decide)
  obtain ⟨c,d,cd,hd⟩ := adj 2 0 (by decide)
  obtain ⟨e,t,et,ht⟩ := adj 3 0 (by decide)
  have p := link ab cd hb hd (adj 1 2 (by decide))
  have q := link ab et hb ht (adj 1 3 (by decide))
  have r := link cd et hd ht (adj 2 3 (by decide))
  rcases p with ⟨rfl,bd⟩ | ⟨rfl,ac⟩ <;>
    rcases q with ⟨rfl,bt⟩ | ⟨rfl,ae⟩ <;>
    rcases r with ⟨hr,dt⟩ | ⟨hr,ce⟩ <;>
    first | exact forbidden_four free _ _ _ _ ab cd et bd bt dt
          | exact forbidden_four free _ _ _ _ ab.symm cd.symm et.symm ac ae ce
          | grind

theorem cover_iff {V : Type*} (G : SimpleGraph V) :
    Erdos595.IsCountableUnionOfTriangleFree (lift G) ↔
      Erdos595.IsCountableUnionOfTriangleFree G := by
  classical
  constructor
  · rintro ⟨H,clean,union⟩
    refine ⟨fun n => (H n).comap point, ?_, ?_⟩
    · intro n s hs
      obtain ⟨x,y,z,xy,xz,yz,_⟩ := is3Clique_iff.mp hs
      exact clean n {point x,point y,point z} (is3Clique_triple_iff.mpr ⟨xy,xz,yz⟩)
    · ext x y
      rw [←point_adj G,union,iSup_adj,iSup_adj]
      rfl
  · rintro ⟨H,clean,rfl⟩
    refine ⟨fun n => lift (H n), fun n => triangle_free _ (clean n), ?_⟩
    ext x y
    rw [iSup_adj]
    change (∃ a b, (⨆ i, H i).Adj a b ∧ x - y = root a b) ↔ _
    simp only [iSup_adj]
    constructor
    · rintro ⟨a,b,⟨i,e⟩,h⟩
      exact ⟨i,a,b,e,h⟩
    · rintro ⟨i,a,b,e,h⟩
      exact ⟨a,b,⟨i,e⟩,h⟩

/-- Translation preserves adjacency in each layer, including every lifted
triangle-free member of a cover. -/
theorem translate_adj {V : Type*} (G : SimpleGraph V) (x y z : Group V) :
    (lift G).Adj (x + z) (y + z) ↔ (lift G).Adj x y := by
  change (∃ a b, G.Adj a b ∧ _ = _) ↔ ∃ a b, G.Adj a b ∧ _ = _
  simp only [add_sub_add_right_eq_sub]

/-- Erdős 595 is equivalent to the same existence problem restricted to the
free exponent-four Cayley lifts. -/
theorem root_equivalence :
    (∃ (V : Type) (_ : Infinite V) (G : SimpleGraph V),
      G.CliqueFree 4 ∧ ¬ Erdos595.IsCountableUnionOfTriangleFree G) ↔
    (∃ (V : Type) (_ : Infinite V) (G : SimpleGraph V),
      (lift G).CliqueFree 4 ∧ ¬ Erdos595.IsCountableUnionOfTriangleFree (lift G)) := by
  constructor
  · rintro ⟨V,i,G,free,hard⟩
    exact ⟨V,i,G,four_free G free,fun cover => hard ((cover_iff G).mp cover)⟩
  · rintro ⟨V,i,G,free,hard⟩
    exact ⟨Group V,Infinite.of_injective point point_injective,lift G,free,hard⟩

end W868.AbelianRoot
#print axioms W868.AbelianRoot.four_free
#print axioms W868.AbelianRoot.cover_iff

#print axioms W868.AbelianRoot.translate_adj
#print axioms W868.AbelianRoot.root_equivalence
