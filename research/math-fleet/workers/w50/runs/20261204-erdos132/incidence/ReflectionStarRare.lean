import ReflectionCanonicalRare
import PlanarGram

namespace Erdos132.ReflectionStarRare
open Finset OMA.S_erdos_132 Erdos132.PlanarGram
open scoped Classical

def flip (p : Plane) : Plane := !₂[p 0,-p 1]
def partner (c z : Plane) : Plane := !₂[2*c 0-z 0,z 1]

theorem difference (p z : Plane) :
    sqDist (flip p) z-sqDist p z=4*p 1*z 1 := by
  rw [sqDist_coords,sqDist_coords]
  change (p 0-z 0)^2+(-p 1-z 1)^2-((p 0-z 0)^2+(p 1-z 1)^2)=_
  ring

private theorem ext_plane {p q : Plane} (hx : p 0=q 0) (hy : p 1=q 1) : p=q := by
  ext i
  fin_cases i
  · exact hx
  · exact hy

/-- Same original distance and the same reflected distance to an off-axis
centre force a common height and just two possible horizontal coordinates. -/
theorem equal_ranges {c a z : Plane} (off : c 1≠0)
    (old : sqDist c z=sqDist c a) (new : sqDist (flip c) z=sqDist (flip c) a) :
    z=a ∨ z=partner c a := by
  have az := difference c z
  have aa := difference c a
  have mult : (4*c 1)*(z 1-a 1)=0 := by linear_combination -az+aa+new-old
  have hy := sub_eq_zero.mp ((mul_eq_zero.mp mult).resolve_left
    (mul_ne_zero (by norm_num) off))
  rw [sqDist_coords,sqDist_coords,hy] at old
  have horizontal : (z 0-a 0)*(z 0+a 0-2*c 0)=0 := by linear_combination old
  rcases mul_eq_zero.mp horizontal with same|opposite
  · exact Or.inl (ext_plane (sub_eq_zero.mp same) hy)
  · right
    apply ext_plane
    · change z 0=2*c 0-a 0
      linarith only [opposite]
    · exact hy

/-- A uniformly changed class supported on a reflection star contributes
each realized length to the canonical Erdős 132 rare spectrum. -/
theorem star {A : Finset Plane} {c a : Plane} {d h : ℝ}
    (hn : 2≤A.card) (hc : c∈A) (ha : a∈A) (ne : c≠a)
    (witness : dist c a=d) (off : c 1≠0)
    (incident : ∀ e∈A.offDiag, dist e.1 e.2=d → e.1=c ∨ e.2=c)
    (scaled : ∀ z∈A, dist c z=d → sqDist (flip c) z=h*d^2) :
    pairMultiplicity A d≤2 ∧ d∈rareDistances A := by
  classical
  let E : Finset (Plane × Plane) := {(c,a),(c,partner c a)}
  have size : E.card≤2 := by
    have bound := Finset.card_insert_le (c,a) ({(c,partner c a)} : Finset (Plane × Plane))
    simpa [E] using bound
  have reps (z : Plane) (hz : z∈A) (eq : dist c z=d) : (c,z)∈E := by
    have old : sqDist c z=sqDist c a := by simp only [sqDist,eq,witness]
    have new := (scaled z hz eq).trans (scaled a ha witness).symm
    rcases equal_ranges off old new with rfl|rfl <;> simp [E]
  apply ReflectionCanonicalRare.two_edge_cover (p:=(c,a))
    (mem_offDiag.mpr ⟨hc,ha,ne⟩) witness hn E size
  rintro ⟨x,y⟩ hxy length
  obtain ⟨hx,hy,_⟩ := mem_offDiag.mp hxy
  rcases incident (x,y) hxy length with xc|yc
  · change x=c at xc
    subst x
    exact Or.inl (reps y hy length)
  · change y=c at yc
    subst y
    exact Or.inr (reps x hx (by simpa only [dist_comm c x] using length))

end Erdos132.ReflectionStarRare
#print axioms Erdos132.ReflectionStarRare.difference
#print axioms Erdos132.ReflectionStarRare.equal_ranges
#print axioms Erdos132.ReflectionStarRare.star
