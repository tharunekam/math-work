module
prelude
public import Init.Data.List.Perm
public import Init.Omega
public import Init.ByCases

@[expose] public section
namespace Erdos41.NearTripleDeformation

structure Sites where
  a : Nat
  b : Nat
  c : Nat

def Sites.indices (t : Sites) : List Nat := [t.a, t.b, t.c]

def Sites.value (t : Sites) (f : Nat → Int) : Int :=
  f t.a + f t.b + f t.c

def difference (f : Nat → Int) (s t : Sites) : Int :=
  s.value f - t.value f

def B3 (f : Nat → Int) : Prop :=
  ∀ s t : Sites, s.value f = t.value f → s.indices.Perm t.indices

/-- The signed multiplicity form of each nonzero near collision agrees
on both candidate nonnegative perturbations. -/
def AgreeNear (f u v : Nat → Int) (H : Int) : Prop :=
  ∀ s t : Sites, difference f s t ≠ 0 →
    -(6*H) ≤ difference f s t → difference f s t ≤ 6*H →
    difference u s t = difference v s t

def bounded (u : Nat → Int) (H : Int) : Prop := ∀ i, 0 ≤ u i ∧ u i ≤ H

theorem form_bounds {u : Nat → Int} {H : Int} (h : bounded u H) (s t : Sites) :
    -(3*H) ≤ difference u s t ∧ difference u s t ≤ 3*H := by
  obtain ⟨_,_⟩ := h s.a
  obtain ⟨_,_⟩ := h s.b
  obtain ⟨_,_⟩ := h s.c
  obtain ⟨_,_⟩ := h t.a
  obtain ⟨_,_⟩ := h t.b
  obtain ⟨_,_⟩ := h t.c
  unfold difference Sites.value
  omega

theorem symmetric {f u v : Nat → Int} {H : Int} (same : AgreeNear f u v H) :
    AgreeNear f v u H := by
  intro s t nz lo hi
  exact (same s t nz lo hi).symm

theorem preserves {f u v : Nat → Int} {H : Int} (old : B3 f)
    (hu : bounded u H) (hv : bounded v H) (same : AgreeNear f u v H) :
    B3 (fun i => f i + u i - v i) := by
  intro s t collision
  have hu' := form_bounds hu s t
  have hv' := form_bounds hv s t
  have relation : difference f s t + difference u s t - difference v s t = 0 := by
    unfold difference Sites.value
    change (f s.a + u s.a - v s.a) + (f s.b + u s.b - v s.b) + (f s.c + u s.c - v s.c) = (f t.a + u t.a - v t.a) + (f t.b + u t.b - v t.b) + (f t.c + u t.c - v t.c) at collision
    omega
  by_cases zero : difference f s t = 0
  · apply old s t
    unfold difference at zero
    omega
  · have eq := same s t zero (by omega) (by omega)
    omega

/-- Every distinct pair of trials has a near triple relation which distinguishes
it, whenever the two opposite moves cannot both preserve the original row. -/
theorem distinguishes {f u v : Nat → Int} {H : Int} (old : B3 f)
    (hu : bounded u H) (hv : bounded v H)
    (rigid : ¬(B3 (fun i => f i + u i - v i) ∧ B3 (fun i => f i + v i - u i))) :
    ∃ s t : Sites, difference f s t ≠ 0 ∧
      -(6*H) ≤ difference f s t ∧ difference f s t ≤ 6*H ∧
      difference u s t ≠ difference v s t := by
  apply Classical.byContradiction
  intro none
  have same : AgreeNear f u v H := by
    intro s t nz lo hi
    apply Classical.byContradiction
    intro ne
    exact none ⟨s,t,nz,lo,hi,ne⟩
  exact rigid ⟨preserves old hu hv same, preserves old hv hu (symmetric same)⟩

end Erdos41.NearTripleDeformation
#print axioms Erdos41.NearTripleDeformation.form_bounds
#print axioms Erdos41.NearTripleDeformation.preserves
#print axioms Erdos41.NearTripleDeformation.distinguishes
