import ReflectionShapeRare
import ReflectionApollonius

namespace Erdos132.ReflectionPartitionRare
open Finset OMA.S_erdos_132 Erdos132.PlanarGram
open scoped Classical

/-- A horizontal common-reflection cut. The two parts contain the off-axis
sites. All genuine changes have one common squared-length scale k+1, and
a marked distance identifies exactly the cross edges of the cut. -/
structure Cut (A B P Q : Finset Plane) (M : Finset ℝ) (k : ℝ) : Prop where
  left_in : P⊆A
  right_in : Q⊆A
  left_out : ∀ u∈P, u∉B
  right_out : ∀ u∈Q, u∉B
  left_high : ∀ u∈P, u 1≠0
  right_high : ∀ u∈Q, u 1≠0
  disjoint : Disjoint P Q
  exterior : A \ B ⊆ P∪Q
  left_exists : P.Nonempty
  right_exists : Q.Nonempty
  scaled : ∀ u∈P, ∀ v∈Q, k*sqDist u v=4*u 1*v 1
  marked : ∀ u∈P, ∀ v∈Q, dist u v∈M
  realized : ∀ d∈M, ∃ u∈P, ∃ v∈Q, dist u v=d
  cover : ∀ e∈A.offDiag, dist e.1 e.2∈M →
    (e.1∈P ∧ e.2∈Q) ∨ (e.2∈P ∧ e.1∈Q)

theorem Cut.swap {A B P Q : Finset Plane} {M : Finset ℝ} {k : ℝ}
    (s : Cut A B P Q M k) : Cut A B Q P M k where
  left_in := s.right_in
  right_in := s.left_in
  left_out := s.right_out
  right_out := s.left_out
  left_high := s.right_high
  right_high := s.left_high
  disjoint := s.disjoint.symm
  exterior := by simpa only [Finset.union_comm Q P] using s.exterior
  left_exists := s.right_exists
  right_exists := s.left_exists
  scaled := by
    intro v hv u hu
    have eq := s.scaled u hu v hv
    rw [sqDist,dist_comm] at eq
    change k*dist v u^2=_
    linear_combination eq
  marked := fun v hv u hu => (dist_comm u v) ▸ s.marked u hu v hv
  realized := by
    intro d hd
    obtain ⟨u,hu,v,hv,eq⟩ := s.realized d hd
    exact ⟨v,hv,u,hu,(dist_comm v u).trans eq⟩
  cover := by
    intro e he hm
    rcases s.cover e he hm with h|h
    · exact Or.inr ⟨h.2,h.1⟩
    · exact Or.inl ⟨h.2,h.1⟩

private theorem singleton {A B Q : Finset Plane} {M : Finset ℝ} {k : ℝ} {c : Plane}
    (hn : 2≤A.card) (sb : B⊆A) (line : Collinear ℝ (B : Set Plane))
    (s : Cut A B {c} Q M k) : A.card≤4*(rareDistances A).card+2 := by
  classical
  have hc : c∈({c} : Finset Plane) := mem_singleton_self _
  have cq : c∉Q := fun h => Finset.disjoint_left.mp s.disjoint hc h
  have witness (d : ℝ) (hd : d∈M) : ∃z∈Q, c≠z ∧ dist c z=d := by
    obtain ⟨u,hu,z,hz,eq⟩ := s.realized d hd
    have uc := mem_singleton.mp hu
    subst u
    exact ⟨z,hz,fun he => cq (he.symm ▸ hz),eq⟩
  apply ReflectionShapeRare.star c M (k+1) hn sb line (s.left_in hc)
    (s.left_out c hc) (s.left_high c hc)
  · intro z hz ne
    rcases mem_union.mp (s.exterior hz) with hc'|hq
    · exact (ne (mem_singleton.mp hc')).elim
    · exact s.marked c hc z hq
  · intro d hd
    obtain ⟨z,hz,ne,eq⟩ := witness d hd
    exact ⟨z,s.right_in hz,ne,eq⟩
  · intro e he hm
    rcases s.cover e he hm with h|h
    · exact Or.inl (mem_singleton.mp h.1)
    · exact Or.inr (mem_singleton.mp h.1)
  · intro z hz hm
    obtain ⟨w,_,cw,len⟩ := witness (dist c z) hm
    have pos : 0<dist c z := len ▸ dist_pos.mpr cw
    have cz : c≠z := dist_pos.mp pos
    have e : (c,z)∈A.offDiag := mem_offDiag.mpr ⟨s.left_in hc,hz,cz⟩
    have zq : z∈Q := by
      rcases s.cover (c,z) e hm with hit|hit
      · exact hit.2
      · exact (cq hit.2).elim
    have delta := ReflectionStarRare.difference c z
    have scale := s.scaled c hc z zq
    change sqDist (ReflectionStarRare.flip c) z=(k+1)*sqDist c z
    linear_combination delta-scale

private theorem two_rows {A B P Q : Finset Plane} {M : Finset ℝ} {k : ℝ}
    (s : Cut A B P Q M k) (many : 1<P.card) (k0 : k≠0) (km : k+2≠0) : Q.card≤2 := by
  obtain ⟨p,hp,q,hq,ne⟩ := Finset.one_lt_card.mp many
  exact ReflectionApollonius.opposite_card Q k0 km ne (s.scaled p hp) (s.scaled q hq)

private theorem index {p q a b x y : Plane}
    (u : x∈({p,q} : Finset Plane)) (v : y∈({a,b} : Finset Plane)) :
    ∃i, (x,y)=ReflectionFourRare.cross p q a b i := by
  simp only [mem_insert,mem_singleton] at u v
  rcases u with rfl|rfl <;> rcases v with rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩

/-- The canonical estimate needs no assumed star or rectangle classification.
It follows from a common geometric reflection with positive unequal scale. -/
theorem quarter {A B P Q : Finset Plane} {M : Finset ℝ} {k : ℝ}
    (hn : 2≤A.card) (sb : B⊆A) (line : Collinear ℝ (B : Set Plane))
    (k0 : k≠0) (positive : 0<k+1) (s : Cut A B P Q M k) :
    A.card≤4*(rareDistances A).card+2 := by
  classical
  have lp := Finset.card_pos.mpr s.left_exists
  have rp := Finset.card_pos.mpr s.right_exists
  by_cases one : P.card=1
  · obtain ⟨c,rfl⟩ := Finset.card_eq_one.mp one
    exact singleton hn sb line s
  by_cases one' : Q.card=1
  · obtain ⟨c,rfl⟩ := Finset.card_eq_one.mp one'
    exact singleton hn sb line s.swap
  have km : k+2≠0 := by linarith
  have uq := two_rows s (by omega) k0 km
  have up := two_rows s.swap (by omega) k0 km
  obtain ⟨p,q,pq,rfl⟩ := Finset.card_eq_two.mp (show P.card=2 by omega)
  obtain ⟨a,b,ab,rfl⟩ := Finset.card_eq_two.mp (show Q.card=2 by omega)
  apply ReflectionShapeRare.four M k hn sb line ?_ (s.left_out p (by simp))
    (s.left_out q (by simp)) k0 (s.left_high p (by simp)) (s.left_high q (by simp))
    (s.right_high a (by simp)) (s.right_high b (by simp)) pq ab s.scaled s.marked
  · intro z hz
    have h := s.exterior hz
    simpa only [mem_union,mem_insert,mem_singleton,or_assoc] using h
  · intro d hd
    obtain ⟨u,hu,v,hv,eq⟩ := s.realized d hd
    have uv : u≠v := fun h => Finset.disjoint_left.mp s.disjoint hu (h.symm ▸ hv)
    exact ⟨(u,v),mem_offDiag.mpr ⟨s.left_in hu,s.right_in hv,uv⟩,eq⟩
  · rintro ⟨u,v⟩ he hm
    rcases s.cover (u,v) he hm with h|h
    · obtain ⟨i,i_eq⟩ := index h.1 h.2
      exact ⟨i,Or.inl i_eq⟩
    · obtain ⟨i,i_eq⟩ := index h.1 h.2
      exact ⟨i,Or.inr i_eq⟩

end Erdos132.ReflectionPartitionRare
#print axioms Erdos132.ReflectionPartitionRare.Cut.swap
#print axioms Erdos132.ReflectionPartitionRare.quarter
