import ResidualPhysicalInputs
import BarycentricExtensions

namespace Erdos132.ResidualResidues

open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ExtensionAnchors (det)
open Erdos132.BarycentricExtensions (Triangle Represents forced)
open Erdos132.ResidualScreen (Triple Geometry frame samePins)
open Erdos132.TenResidualExtensions (Carrier)

theorem unique_contacts (P : ℕ→Plane) (p q : Plane) (L : ℝ) (nz : L≠0) (s : Triple)
    (ind : det (P s.1) (P s.2.1) (P s.2.2)≠0) (k : Option Triple) (hue : ℕ→ℝ)
    (hp : observes P p L hue s k) (hq : observes P q L hue s k) : p=q := by
  have eq := (observed_deltas P p L hue s k hp).symm.trans (observed_deltas P q L hue s k hq)
  have d₁ := mul_left_cancel₀ nz (congrArg Prod.fst eq)
  have d₂ := mul_left_cancel₀ nz (congrArg Prod.snd eq)
  let t : Triangle ℕ := ⟨s.1,s.2.1,s.2.2⟩
  let u:=sqDist p (P s.1)-sqDist p (P s.2.1)
  let v:=sqDist p (P s.1)-sqDist p (P s.2.2)
  have h₁:=forced P p t u v ind rfl rfl
  have h₂:=forced P q t u v ind d₁ d₂
  ext j
  exact (h₁ j).trans (h₂ j).symm

theorem matching_observer (g : Geometry) (c : Carrier) (P : ℕ→Plane) (L : ℝ) (nz : L≠0)
    (s : Triple) (k : Option Triple) (value : ℕ→ℝ) (z : ℕ)
    (seen : samePins c (frame g c s) k z=true)
    (rad : ∀ i, i=s.1 ∨ i=s.2.1 ∨ i=s.2.2 → L*sqDist (P z) (P i)=value (c.hue z i)) :
    observes P (P z) L value s k := by
  have a:=rad s.1 (Or.inl rfl)
  have b:=rad s.2.1 (Or.inr (Or.inl rfl))
  have d:=rad s.2.2 (Or.inr (Or.inr rfl))
  cases k with
  | none =>
    have ids : c.hue z s.1=c.hue z s.2.1 ∧ c.hue z s.1=c.hue z s.2.2 := by
      simpa [samePins,frame] using seen
    constructor
    · exact mul_left_cancel₀ nz ((a.trans (congrArg value ids.1)).trans b.symm)
    · exact mul_left_cancel₀ nz ((a.trans (congrArg value ids.2)).trans d.symm)
  | some t =>
    have ids : c.hue z s.1=t.1 ∧ c.hue z s.2.1=t.2.1 ∧ c.hue z s.2.2=t.2.2 := by
      simp only [samePins,frame,Bool.and_eq_true,beq_iff_eq] at seen
      tauto
    exact ⟨(a.trans (congrArg value ids.1)).symm,
      (b.trans (congrArg value ids.2.1)).symm,(d.trans (congrArg value ids.2.2)).symm⟩

theorem actual_site {g : Geometry} [NeZero g.p] {c : Carrier} {i j h : ℕ}
    (ij : i<j) (jh : j<h) (ht : h<10) (size : 10≤c.sites)
    (tested : Erdos132.ResidualScreen.shard g c i=true) (notflat : (i,j,h)∉g.flatTriangles)
    (p : Plane) (P : ℕ→Plane) (L : ℝ) (nz : L≠0)
    (triangle : det (P i) (P j) (P h)≠0) (k : Option Triple)
    (listed : k∈Erdos132.ResidualScreen.oldTriples g.old)
    (f : Polynomial ℤ) (monic : f.Monic) (irr : Irreducible (f.map (algebraMap ℤ ℚ)))
    (E : Polynomial ℚ →+* ℝ) (F : Polynomial ℤ →+* ZMod g.p)
    (rootE : E (f.map (algebraMap ℤ ℚ))=0) (rootF : F f=0)
    (hue : ℕ→Polynomial ℤ) (v : ℕ→ℕ→Polynomial ℤ)
    (rh : ∀ z,F (hue z)=finiteHue g z) (rv : ∀ a b,F (v a b)=finiteMatrix g c a b)
    (oldMeasure : ∀ a<10,∀ b<10,E ((v a b).map (algebraMap ℤ ℚ))=L*sqDist (P a) (P b))
    (fullMeasure : ∀ a<c.sites,∀ b<10,
      L*sqDist (P a) (P b)=E ((hue (c.hue a b)).map (algebraMap ℤ ℚ)))
    (T : Finset ℝ) (small : T.card≤7)
    (included : ∀ z∈g.old,∃ d∈T,E ((hue z).map (algebraMap ℤ ℚ))=L*d)
    (spokes : ∀ w<10,sqDist p (P w)∈T)
    (radius : observes P p L (fun z=>E ((hue z).map (algebraMap ℤ ℚ))) (i,j,h) k) :
    ∃ z<c.sites, P z=p := by
  have hi : i<10 := by omega
  have hj : j<10 := by omega
  obtain ⟨pin,scale,real⟩:=physical_inputs P p L (i,j,h) hi hj ht k g.old E hue v
    radius oldMeasure T included spokes
  obtain ⟨z,hz,matchZ⟩:=admitted g c ij jh ht tested notflat listed f monic irr E F rootE rootF
    hue v rh rv T small scale pin real
  have hz' := matching_observer g c P L nz (i,j,h) k
    (fun x=>E ((hue x).map (algebraMap ℤ ℚ))) z matchZ (by
      intro a ha
      rcases ha with rfl|rfl|rfl
      · exact fullMeasure z hz _ hi
      · exact fullMeasure z hz _ hj
      · exact fullMeasure z hz _ ht)
  exact ⟨z,hz,unique_contacts P _ p L nz (i,j,h) triangle k _ hz' radius⟩

#print axioms unique_contacts
#print axioms matching_observer
#print axioms actual_site

end Erdos132.ResidualResidues
