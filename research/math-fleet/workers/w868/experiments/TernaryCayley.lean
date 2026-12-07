import W868Draft.TernaryRoot
import FormalConjectures.ErdosProblems.«595»

set_option autoImplicit false
set_option warningAsError true

namespace W868.TernaryRoot

open SimpleGraph

/-- The free Cayley graph of exponent three. -/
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

private theorem link {V : Type*} {G : SimpleGraph V} {x y z : Group V} {a b c d : V}
    (ab : G.Adj a b) (cd : G.Adj c d) (hy : y - x = root a b)
    (hz : z - x = root c d) (yz : (lift G).Adj y z) :
    (a = c ∧ G.Adj b d) ∨ (b = d ∧ G.Adj a c) ∨ (a = d ∧ b = c) := by
  obtain ⟨i,j,ij,hi⟩ := yz
  have eq : root a b - root c d = root i j := by rw [←hy,←hz,←hi]; abel
  rcases root_difference ab.ne cd.ne ij.ne eq with ⟨ac,id,jb⟩ | ⟨bd,ia,jc⟩ | ⟨ad,bc,_,_⟩
  · exact Or.inl ⟨ac, jb ▸ id ▸ ij.symm⟩
  · exact Or.inr (Or.inl ⟨bd, ia ▸ jc ▸ ij⟩)
  · exact Or.inr (Or.inr ⟨ad,bc⟩)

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
  rcases p with ⟨pap,bd⟩ | ⟨pbn,ac⟩ | ⟨pad,pbc⟩ <;>
    rcases q with ⟨qap,bt⟩ | ⟨qbn,ae⟩ | ⟨qat,qbe⟩ <;>
    rcases r with ⟨hr,dt⟩ | ⟨hr,ce⟩ | ⟨rct,rde⟩ <;>
    subst_vars <;>
    first | exact forbidden_four free _ _ _ _ ab cd et bd bt dt
          | exact forbidden_four free _ _ _ _ ab.symm cd.symm et.symm ac ae ce
          | grind


/-- The only triangle above a triangle-free base is an affine line. In particular,
an edge has at most one common neighbour. -/
theorem unique_neighbour {V : Type*} (G : SimpleGraph V) (free : G.CliqueFree 3)
    {x y z w : Group V} (xy : (lift G).Adj x y) (xz : (lift G).Adj x z)
    (yz : (lift G).Adj y z) (xw : (lift G).Adj x w) (yw : (lift G).Adj y w) : z = w := by
  classical
  obtain ⟨a,b,ab,hb⟩ := xy.symm
  have reverse {u : Group V} (xu : (lift G).Adj x u) (yu : (lift G).Adj y u) :
      u-x = root b a := by
    obtain ⟨c,d,cd,hd⟩ := xu.symm
    rcases link ab cd hb hd yu with ⟨rfl,bd⟩ | ⟨rfl,ac⟩ | ⟨rfl,rfl⟩
    · exact False.elim (free {a,b,d} (is3Clique_triple_iff.mpr ⟨ab,cd,bd⟩))
    · exact False.elim (free {a,c,b} (is3Clique_triple_iff.mpr ⟨ac,ab,cd⟩))
    · exact hd
  exact sub_left_inj.mp ((reverse xz yz).trans (reverse xw yw).symm)

def belowThird {X : Type*} [LinearOrder X] (H : SimpleGraph X) (x y : X) : Prop :=
  ∃ z, H.Adj x z ∧ H.Adj y z ∧ x < z ∧ y < z

def splitLayer {X : Type*} [LinearOrder X] (H : SimpleGraph X) (flag : Prop) : SimpleGraph X where
  Adj x y := H.Adj x y ∧ (belowThird H x y ↔ flag)
  symm := ⟨by
    rintro x y ⟨xy,iff⟩
    refine ⟨xy.symm,Iff.trans ?_ iff⟩
    unfold belowThird
    aesop⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem split_free {X : Type*} [LinearOrder X] (H : SimpleGraph X)
    (unique : ∀ {x y z w}, H.Adj x y → H.Adj x z → H.Adj y z → H.Adj x w → H.Adj y w → z = w)
    (flag : Prop) : (splitLayer H flag).CliqueFree 3 := by
  classical
  intro t ht
  obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp ht
  have ends {x y z : X} (xy : H.Adj x y) (xz : H.Adj x z) (yz : H.Adj y z) :
      belowThird H x y ↔ x < z ∧ y < z := by
    constructor
    · rintro ⟨w,xw,yw,xlt,ylt⟩
      exact unique xy xw yw xz yz ▸ And.intro xlt ylt
    · exact fun h => ⟨z,xz,yz,h⟩
  have h₁ := (ends ab.1 ac.1 bc.1).symm.trans ab.2
  have h₂ := (ends ac.1 ab.1 bc.1.symm).symm.trans ac.2
  have h₃ := (ends bc.1 ab.1.symm ac.1.symm).symm.trans bc.2
  have nab := ab.1.ne
  have nac := ac.1.ne
  have nbc := bc.1.ne
  grind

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
    let _ : LinearOrder (Group V) := linearOrderOfSTO WellOrderingRel
    let L (n : ℕ) := splitLayer (lift (H (n/2))) (n % 2 = 1)
    refine ⟨L,fun n => split_free _ (unique_neighbour _ (clean (n/2))) _,?_⟩
    ext x y
    rw [iSup_adj]
    constructor
    · rintro ⟨a,b,ab,eq⟩
      obtain ⟨i,hi⟩ := iSup_adj.mp ab
      have edge : (lift (H i)).Adj x y := ⟨a,b,hi,eq⟩
      by_cases e : belowThird (lift (H i)) x y
      · refine ⟨2*i+1,?_⟩
        change (lift (H ((2*i+1)/2))).Adj x y ∧ (_ ↔ (2*i+1)%2=1)
        simpa only [show (2*i+1)/2 = i by omega,show (2*i+1)%2 = 1 by omega] using
          And.intro edge (show belowThird (lift (H i)) x y ↔ 1=1 from iff_of_true e rfl)
      · refine ⟨2*i,?_⟩
        change (lift (H ((2*i)/2))).Adj x y ∧ (_ ↔ (2*i)%2=1)
        simpa only [show (2*i)/2 = i by omega,show (2*i)%2 = 0 by omega] using
          And.intro edge (show belowThird (lift (H i)) x y ↔ (0:ℕ)=1 from iff_of_false e (by decide))
    · rintro ⟨i,hit⟩
      obtain ⟨a,b,ab,eq⟩ := hit.1
      exact ⟨a,b,iSup_adj.mpr ⟨i/2,ab⟩,eq⟩


/-- A nonempty edge gives a genuine affine triangle in characteristic three. -/
theorem affine_triangle {V : Type*} (G : SimpleGraph V) {a b : V} (edge : G.Adj a b) :
    ¬ (lift G).CliqueFree 3 := by
  classical
  let r := root a b
  let s := root b a
  have r0 : (lift G).Adj r 0 := ⟨a,b,edge,sub_zero _⟩
  have s0 : (lift G).Adj s 0 := ⟨b,a,edge.symm,sub_zero _⟩
  have rs : (lift G).Adj r s := ⟨b,a,edge.symm,reverse_difference a b⟩
  exact (is3Clique_triple_iff.mpr ⟨r0.symm,s0.symm,rs⟩).not_cliqueFree

/-- A lifted nonempty triangle-free graph needs exactly two triangle-free layers. -/
theorem exact_two {V : Type*} (G : SimpleGraph V) (free : G.CliqueFree 3)
    {a b : V} (edge : G.Adj a b) :
    ¬ (lift G).CliqueFree 3 ∧ ∃ P Q : SimpleGraph (Group V),
      P.CliqueFree 3 ∧ Q.CliqueFree 3 ∧ lift G = P ⊔ Q := by
  classical
  let _ : LinearOrder (Group V) := linearOrderOfSTO WellOrderingRel
  refine ⟨affine_triangle G edge,splitLayer (lift G) True,splitLayer (lift G) False,
    split_free _ (unique_neighbour G free) _,split_free _ (unique_neighbour G free) _,?_⟩
  ext x y
  change (lift G).Adj x y ↔ (_ ∧ (_ ↔ True)) ∨ (_ ∧ (_ ↔ False))
  tauto

/-- Translation preserves the lifted graph. -/
theorem translate_adj {V : Type*} (G : SimpleGraph V) (x y z : Group V) :
    (lift G).Adj (x + z) (y + z) ↔ (lift G).Adj x y := by
  change (∃ a b, G.Adj a b ∧ _ = _) ↔ ∃ a b, G.Adj a b ∧ _ = _
  simp only [add_sub_add_right_eq_sub]

/-- Erdős 595 is equivalent to the same existence problem restricted to the
free exponent-three Cayley lifts. -/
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

end W868.TernaryRoot
#print axioms W868.TernaryRoot.point_adj
#print axioms W868.TernaryRoot.four_free
#print axioms W868.TernaryRoot.unique_neighbour
#print axioms W868.TernaryRoot.split_free
#print axioms W868.TernaryRoot.cover_iff
#print axioms W868.TernaryRoot.translate_adj
#print axioms W868.TernaryRoot.root_equivalence

#print axioms W868.TernaryRoot.affine_triangle
#print axioms W868.TernaryRoot.exact_two
