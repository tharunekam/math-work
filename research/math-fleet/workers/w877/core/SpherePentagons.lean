import Lean

namespace W877Sphere

structure Graph (V : Type) where
  adj : V → V → Prop
  symm : ∀ {x y}, adj x y → adj y x
  irrefl : ∀ x, ¬ adj x x
  codegree : ∀ {v y x w}, v ≠ y → adj v x → adj x y → adj v w → adj w y → x = w

variable {V : Type} (G : Graph V)

def Parent (v y x : V) : Prop := G.adj v x ∧ G.adj x y

def Sphere (v y : V) : Prop :=
  v ≠ y ∧ ¬ G.adj v y ∧ ∃ x, Parent G v y x

def Pentagon (v x y z w : V) : Prop :=
  G.adj v x ∧ G.adj x y ∧ G.adj y z ∧ G.adj z w ∧ G.adj w v ∧
  v ≠ y ∧ v ≠ z ∧ x ≠ z ∧ x ≠ w ∧ y ≠ w

def Opposite (v y z : V) : Prop :=
  Sphere G v y ∧ Sphere G v z ∧ G.adj y z ∧
  ∀ x w, Parent G v y x → Parent G v z w → x ≠ w

theorem pentagon_opposite {v x y z w : V} (h : Pentagon G v x y z w) :
    Opposite G v y z := by
  obtain ⟨vx, xy, yz, zw, wv, vy, vz, xz, xw, yw⟩ := h
  have left : ¬ G.adj v y := fun edge =>
    yw (G.codegree vz edge yz (G.symm wv) (G.symm zw))
  have right : ¬ G.adj v z := fun edge =>
    xz (G.codegree vy vx xy edge (G.symm yz))
  refine ⟨⟨vy, left, x, vx, xy⟩, ⟨vz, right, w, G.symm wv, G.symm zw⟩, yz, ?_⟩
  intro p q hp hq
  have ep : p = x := G.codegree vy hp.1 hp.2 vx xy
  have eq : q = w := G.codegree vz hq.1 hq.2 (G.symm wv) (G.symm zw)
  simpa only [ep, eq] using xw

theorem unique_pentagon_of_opposite {v y z : V} (h : Opposite G v y z) :
    ∃ p : V × V, Pentagon G v p.1 y z p.2 ∧
      ∀ q : V × V, Pentagon G v q.1 y z q.2 → q = p := by
  obtain ⟨⟨vy, ny, x, vx, xy⟩, ⟨vz, nz, w, vw, wz⟩, yz, separate⟩ := h
  refine ⟨(x,w), ⟨vx, xy, yz, G.symm wz, G.symm vw, vy, vz, ?_,
    separate x w ⟨vx,xy⟩ ⟨vw,wz⟩, ?_⟩, ?_⟩
  · intro e
    exact nz (e ▸ vx)
  · intro e
    exact ny (e.symm ▸ vw)
  · intro q hq
    obtain ⟨vq, qy, _, zq, qv, _⟩ := hq
    exact Prod.ext (G.codegree vy vq qy vx xy)
      (G.codegree vz (G.symm qv) (G.symm zq) vw wz)

theorem opposite_iff_pentagon {v y z : V} :
    Opposite G v y z ↔ ∃ x w, Pentagon G v x y z w := by
  constructor
  · intro h
    obtain ⟨p, hp, _⟩ := unique_pentagon_of_opposite G h
    exact ⟨p.1,p.2,hp⟩
  · rintro ⟨x, w, h⟩
    exact pentagon_opposite G h

end W877Sphere

#eval Lean.versionString
#print axioms W877Sphere.pentagon_opposite
#print axioms W877Sphere.unique_pentagon_of_opposite
#print axioms W877Sphere.opposite_iff_pentagon
