import FieldSpoke5434
import FieldSpokePlaneCover

namespace Erdos132.FieldSpoke.PlaneFrame
open Erdos132.FourCoefficient
open Erdos132.PlanarGram (Plane sqDist)

private theorem constant_edge {r : Model} {s t : ℝ} {x : Nat → Plane}
    (chart : Chart r s t x) {i j : Nat} (hi : i<r.n) (hj : j<r.n) {k : ℤ}
    (entry : edge r i j=constant k) : sqDist (x i) (x j)=(k:ℝ)*s := by
  have h := (chart.realizes i hi j hj).2
  rw [entry] at h
  apply (div_eq_iff chart.nonzero).mp
  simpa [length,constant,eval] using h.symm

private theorem old_metric {r : Model} {s t : ℝ} {x : Nat → Plane} {p : Plane}
    (chart : Chart r s t x) (palette : r.palette=[constant 9,constant 3,constant 1,constant 4])
    {k : Nat} (belongs : length s p (x k)∈r.palette.map (fun v => eval v t)) :
    Special5434.Old s (sqDist (x k) p) := by
  have h : sqDist (x k) p/s=9 ∨ sqDist (x k) p/s=3 ∨ sqDist (x k) p/s=1 ∨ sqDist (x k) p/s=4 := by
    simpa [palette,length,constant,eval,sqDist,dist_comm p (x k)] using belongs
  unfold Special5434.Old
  rcases h with h|h|h|h
  · exact Or.inr (Or.inr (Or.inr ((div_eq_iff chart.nonzero).mp h)))
  · exact Or.inr (Or.inl ((div_eq_iff chart.nonzero).mp h))
  · exact Or.inl (by simpa using (div_eq_iff chart.nonzero).mp h)
  · exact Or.inr (Or.inr (Or.inl ((div_eq_iff chart.nonzero).mp h)))

/-- The recognized word is obtained for every evaluated original field model.
A point with old spokes to four collinear sites is excluded internally. -/
theorem every_exterior_recognized {r : Model} {s t D : ℝ} {x : Nat → Plane} {p : Plane}
    (positive : 0<s) (chart : Chart r s t x) (site : Exterior r s t D x p)
    (distinct : ∀ i<r.n, ∀ j<r.n, i≠j → x i≠x j)
    (special : Option (Nat × Nat)) (short : AnchorCover.check r special=true)
    (bind : AnchorCover.binding r special=true) : InMeasuredGroup r s t D x p := by
  apply recognize_point chart site distinct special short
  intro i j marked old
  have hbind : special=none ∨ (special=some (2,3) ∧ AnchorCover.SpecialShape r) :=
    of_decide_eq_true bind
  rcases hbind with no|⟨pair,n,pal,e04,e05,e45,e41,e51,e02,e03,e12,e13⟩
  · simp [AnchorCover.marked,no] at marked
  · have eq : (2,3)=(min i j,max i j) := by
      simpa [AnchorCover.marked,pair] using marked
    have lo : 2=min i j := congrArg Prod.fst eq
    have hi : 3=max i j := congrArg Prod.snd eq
    have bounds : (i=2 ∧ j=3) ∨ (i=3 ∧ j=2) := by omega
    have pold (k : Nat) (kn : k<r.n) (k2 : k≠2) (k3 : k≠3) :
        Special5434.Old s (sqDist (x k) p) := by
      rcases bounds with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact old_metric chart pal (old k kn k2 k3)
      · exact old_metric chart pal (old k kn k3 k2)
    have sep (k : Nat) (kn : k<r.n) : x k≠p := by
      intro eq
      apply site.disjoint k kn
      simp [eq,length,sqDist]
    apply Special5434.no_exterior (x 0) (x 4) (x 5) (x 1) (x 2) (x 3) p positive
    · simpa using constant_edge chart (by omega) (by omega) e04
    · simpa using constant_edge chart (by omega) (by omega) e05
    · simpa using constant_edge chart (by omega) (by omega) e45
    · simpa using constant_edge chart (by omega) (by omega) e41
    · simpa using constant_edge chart (by omega) (by omega) e51
    · simpa using constant_edge chart (by omega) (by omega) e02
    · simpa using constant_edge chart (by omega) (by omega) e03
    · simpa using constant_edge chart (by omega) (by omega) e12
    · simpa using constant_edge chart (by omega) (by omega) e13
    · exact distinct 0 (by omega) 1 (by omega) (by decide)
    · exact distinct 2 (by omega) 3 (by omega) (by decide)
    · exact sep 2 (by omega)
    · exact sep 3 (by omega)
    · exact pold 0 (by omega) (by decide) (by decide)
    · exact pold 4 (by omega) (by decide) (by decide)
    · exact pold 5 (by omega) (by decide) (by decide)
    · exact pold 1 (by omega) (by decide) (by decide)

end Erdos132.FieldSpoke.PlaneFrame

#print axioms Erdos132.FieldSpoke.PlaneFrame.every_exterior_recognized
