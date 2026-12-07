import W868Draft.ThreeCoordinateMinimum
import W868Draft.FiveGraphTriangles

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace W868.ThreeCoordinate
open SimpleGraph W868.WidthTwoMinimum W868.TriangleRealization W868.FiveFace

def footprint {n : ℕ} (i j k : Fin n) : Finset (Sym2 (Fin n)) :=
  {s(i,j),s(j,k),s(k,i)}

def tripleOn {n m : ℕ} (T : Template n m) (q : Fin n × Fin n × Fin n) : Prop :=
  ∃ p, T.Active p q.1 q.2.1 ∧ T.Active p q.1 q.2.2 ∧ T.Active p q.2.1 q.2.2

noncomputable def liveFaces {n m : ℕ} (T : Template n m) : Finset (Finset (Sym2 (Fin n))) := by
  classical
  exact (Finset.univ.filter (tripleOn T)).image fun q => footprint q.1 q.2.1 q.2.2

theorem mem_live {n m : ℕ} (T : Template n m) (t : Finset (Sym2 (Fin n))) :
    t ∈ liveFaces T ↔ ∃ p i j k, T.Active p i j ∧ T.Active p i k ∧
      T.Active p j k ∧ t = footprint i j k := by
  classical
  constructor
  · intro h
    obtain ⟨⟨i,j,k⟩,hq,e⟩ := Finset.mem_image.mp h
    obtain ⟨p,a,b,c⟩ := (Finset.mem_filter.mp hq).2
    exact ⟨p,i,j,k,a,b,c,e.symm⟩
  · rintro ⟨p,i,j,k,a,b,c,rfl⟩
    exact Finset.mem_image.mpr ⟨(i,j,k),Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,p,a,b,c⟩,rfl⟩

private def targetSide (c : Fin 3) := Finset.univ.erase c

private theorem targetFace (a b c : Fin 3) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    RepresentsFace (⊤ : SimpleGraph (Fin 3)) (targetSide a) (targetSide b) (targetSide c) := by
  have triangle : (⊤ : SimpleGraph (Fin 3)).IsNClique 3 Finset.univ := by
    rw [show (Finset.univ : Finset (Fin 3)) = {0,1,2} by decide]
    exact is3Clique_triple_iff.mpr (by decide)
  have mem : ∀ d : Fin 3, targetSide d ∈ (Finset.univ : Finset (Fin 3)).powersetCard 2 := by decide
  have inj : ∀ i j : Fin 3, i ≠ j → targetSide i ≠ targetSide j := by decide
  exact ⟨Finset.univ,triangle,mem a,mem b,mem c,inj _ _ ab,inj _ _ ac,inj _ _ bc⟩

theorem five_compatible_realizable {n m : ℕ} (T : Template n m)
    (few : (liveFaces T).card ≤ 5) : T.JointlyRealizable := by
  have actual (t : Finset (Sym2 (Fin n))) (ht : t ∈ liveFaces T) : IsEdgeTriangle t := by
    obtain ⟨p,i,j,k,a,b,c,rfl⟩ := (mem_live T t).mp ht
    exact ⟨i,j,k,a.1.ne,c.1.ne,b.1.ne.symm,rfl⟩
  obtain ⟨col,proper⟩ := five_graph_triangles_fold (liveFaces T) actual few
  have free : (⊤ : SimpleGraph (Fin 3)).CliqueFree 4 := by
    intro t ht
    have le := Finset.card_le_univ t
    rw [Fintype.card_fin,ht.card_eq] at le
    omega
  refine ⟨Fin 3,⊤,fun i j => targetSide (col s(i,j)),free,
    fun i j => congrArg (fun e => targetSide (col e)) Sym2.eq_swap,?_⟩
  intro p i j k a b c
  have ht := (mem_live T (footprint i j k)).2 ⟨p,i,j,k,a,b,c,rfl⟩
  have ij : i ≠ j := a.1.ne
  have ik : i ≠ k := b.1.ne
  have jk : j ≠ k := c.1.ne
  have mi : s(i,j) ∈ footprint i j k := by simp [footprint]
  have mj : s(i,k) ∈ footprint i j k := by
    rw [show s(i,k) = s(k,i) from Sym2.eq_swap]
    simp [footprint]
  have mk : s(j,k) ∈ footprint i j k := by simp [footprint]
  apply targetFace
  · exact proper _ ht _ mi _ mj (by grind [Sym2.eq_iff])
  · exact proper _ ht _ mi _ mk (by grind [Sym2.eq_iff])
  · exact proper _ ht _ mj _ mk (by grind [Sym2.eq_iff])

def twoWorlds (q : Fin 5 × Fin 5 × Fin 5) : Bool :=
  triBit (point false false true) q.1 q.2.1 q.2.2 ||
  triBit (point false true true) q.1 q.2.1 q.2.2

theorem twoCover : ∀ a b c : Bool, ∀ i j k : Fin 5,
    (triBit (point a b c) i j k && !twoWorlds (i,j,k)) = false := by decide

theorem worlds_iff (q : Fin 5 × Fin 5 × Fin 5) :
    tripleOn template q ↔ twoWorlds q = true := by
  obtain ⟨i,j,k⟩ := q
  constructor
  · rintro ⟨p,a,b,c⟩
    have h := twoCover (p 0) (p 1) (p 2) i j k
    rw [point_ext] at h
    have on := (triBit_iff _ _ _ _).2 ⟨a,b,c⟩
    simpa [on] using h
  · intro h
    simp [twoWorlds] at h
    rcases h with a | b
    · exact ⟨_,(triBit_iff _ _ _ _).1 a⟩
    · exact ⟨_,(triBit_iff _ _ _ _).1 b⟩

def countedFamily : Finset (Finset (Sym2 (Fin 5))) :=
  (Finset.univ.filter (fun q => twoWorlds q = true)).image
    fun q => footprint q.1 q.2.1 q.2.2

theorem count_exact : (liveFaces template).card = 6 := by
  have same : liveFaces template = countedFamily := by
    classical
    unfold liveFaces countedFamily
    ext f
    constructor
    · intro hf
      obtain ⟨q,hq,e⟩ := Finset.mem_image.mp hf
      exact Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(worlds_iff q).mp (Finset.mem_filter.mp hq).2⟩,e⟩
    · intro hf
      obtain ⟨q,hq,e⟩ := Finset.mem_image.mp hf
      exact Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(worlds_iff q).mpr (Finset.mem_filter.mp hq).2⟩,e⟩
  rw [same]
  decide

def faceSizes : Set ℕ := {a | ∃ (n m : ℕ) (T : Template n m),
  (liveFaces T).card = a ∧ T.AvoidsFour ∧ ¬T.JointlyRealizable}

theorem least_face_count : IsLeast faceSizes 6 := by
  refine ⟨⟨5,3,template,count_exact,avoids_four,not_jointly_realizable⟩,?_⟩
  rintro a ⟨n,m,T,count,_,bad⟩
  by_contra h
  exact bad (five_compatible_realizable T (by omega))

def obstructionProfiles : Set (ℕ × ℕ × ℕ) := {v | ∃ (n m : ℕ) (T : Template n m),
  T.AvoidsFour ∧ ¬T.JointlyRealizable ∧
    v = (Nat.card T.graph.edgeSet, (liveFaces T).card, m)}

theorem least_profile : IsLeast obstructionProfiles (10,6,3) := by
  constructor
  · refine ⟨5,3,template,avoids_four,not_jointly_realizable,?_⟩
    have edges : Nat.card template.graph.edgeSet = 10 := by
      change Nat.card (⊤ : SimpleGraph (Fin 5)).edgeSet = 10
      rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet,
        SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
      decide
    rw [edges,count_exact]
  · rintro v ⟨n,m,T,avoid,bad,rfl⟩
    exact ⟨W868.WidthTwoMinimum.least_obstruction.2 ⟨n,m,T,rfl,avoid,bad⟩,
      least_face_count.2 ⟨n,m,T,rfl,avoid,bad⟩,
      least_dimension.2 ⟨n,T,avoid,bad⟩⟩

end W868.ThreeCoordinate
#print axioms W868.ThreeCoordinate.five_compatible_realizable
#print axioms W868.ThreeCoordinate.twoCover
#print axioms W868.ThreeCoordinate.count_exact
#print axioms W868.ThreeCoordinate.least_face_count
#print axioms W868.ThreeCoordinate.least_profile
