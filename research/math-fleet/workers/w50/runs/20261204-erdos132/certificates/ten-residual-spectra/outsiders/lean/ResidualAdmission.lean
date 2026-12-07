import ResidualRawResidues

namespace Erdos132.ResidualResidues

open Polynomial
open Erdos132.ResidualScreen (Geometry Triple frame compute plus times minus violatesPin wide samePins shard screenedTriangle alternatives)
open Erdos132.ResidualSpecialization (lift_equal bound_image)
open Erdos132.TenResidualExtensions (Carrier)

private theorem card_erase (l : List ℕ) : l.eraseDups.length=l.toFinset.card := by
  have nodup : l.eraseDups.Nodup := by exact?
  rw [←List.toFinset_card_of_nodup nodup]
  congr 1
  ext x
  simp

theorem finite_width (g : Geometry) [NeZero g.p] (c : Carrier) (s : Triple) (k : Option Triple)
    (f : Polynomial ℤ) (monic : f.Monic) (irr : Irreducible (f.map (algebraMap ℤ ℚ)))
    (E : Polynomial ℚ →+* ℝ) (F : Polynomial ℤ →+* ZMod g.p)
    (rootE : E (f.map (algebraMap ℤ ℚ))=0) (rootF : F f=0)
    (hue : ℕ→Polynomial ℤ) (v : ℕ→ℕ→Polynomial ℤ)
    (rh : ∀ i, F (hue i)=finiteHue g i) (rv : ∀ i j,F (v i j)=finiteMatrix g c i j)
    (L : Finset ℝ) (small : L.card≤7) (scale : ℝ)
    (real : ∀ a∈terms hue v g.old s k, ∃ d∈L,E (a.map (algebraMap ℤ ℚ))=scale*d) :
    wide g c (frame g c s) (compute g (frame g c s) k)=false := by
  classical
  let xs:=terms hue v g.old s k
  have df : xs.map F=terms (finiteHue g) (finiteMatrix g c) g.old s k := by
    simpa only [xs,rh,rv] using map_terms F hue v g.old s k
  have raw := raw_width_list g c s k
  rw [←df] at raw
  have small' := bound_image f monic irr E F rootE rootF xs L scale real
  have card : ((xs.map F).map ZMod.val).toFinset.card≤7 := by
    have same : ((xs.map F).map ZMod.val).toFinset=(xs.map F).toFinset.image ZMod.val := by
      ext x
      simp
    rw [same]
    exact Finset.card_image_le.trans (small'.trans small)
  unfold wide
  rw [←raw,card_erase]
  exact decide_eq_false (by omega)

def pinEquation (E : Polynomial ℚ →+* ℝ) (hue : ℕ→Polynomial ℤ) (v : ℕ→ℕ→Polynomial ℤ)
    (s : Triple) : Option Triple → Prop
  | none=>True
  | some q=>E ((first hue v s (some q)).map (algebraMap ℤ ℚ))=
      E (((area v s)*hue q.1).map (algebraMap ℤ ℚ))

theorem finite_pin (g : Geometry) [NeZero g.p] (c : Carrier) (s : Triple) (k : Option Triple)
    (f : Polynomial ℤ) (monic : f.Monic) (irr : Irreducible (f.map (algebraMap ℤ ℚ)))
    (E : Polynomial ℚ →+* ℝ) (F : Polynomial ℤ →+* ZMod g.p)
    (rootE : E (f.map (algebraMap ℤ ℚ))=0) (rootF : F f=0)
    (hue : ℕ→Polynomial ℤ) (v : ℕ→ℕ→Polynomial ℤ)
    (rh : ∀ i, F (hue i)=finiteHue g i) (rv : ∀ i j,F (v i j)=finiteMatrix g c i j)
    (real : pinEquation E hue v s k) :
    violatesPin g (frame g c s) (compute g (frame g c s) k) k=false := by
  cases k with
  | none => rfl
  | some q =>
    have eq := lift_equal f monic irr E F rootE rootF _ _ real
    have residues : first (finiteHue g) (finiteMatrix g c) s (some q) =
        area (finiteMatrix g c) s * finiteHue g q.1 := by
      simpa only [first,area,deltas,Erdos132.ScaledTrilateration.map_norm,
        Erdos132.ScaledTrilateration.map_area,map_mul,map_sub,rh,rv] using eq
    rw [←raw_first,←raw_area] at residues
    change ((compute g (frame g c s) (some q)).e:ZMod g.p) =
      ((frame g c s).area:ZMod g.p) * ((g.val q.1):ZMod g.p) at residues
    rw [←cast_times] at residues
    have nat := congrArg ZMod.val residues
    simp only [ZMod.val_natCast] at nat
    have el : (compute g (frame g c s) (some q)).e < g.p := Nat.mod_lt _ (NeZero.pos g.p)
    have rl : times g.p (frame g c s).area (g.val q.1)<g.p := Nat.mod_lt _ (NeZero.pos g.p)
    rw [Nat.mod_eq_of_lt el,Nat.mod_eq_of_lt rl] at nat
    simp [violatesPin,nat]

/-- Once the two measured inputs have been evaluated at a characteristic-zero root,
every valid geometric descriptor must select an actual carrier index. -/
theorem admitted (g : Geometry) [NeZero g.p] (c : Carrier) {i j h : ℕ}
    (ij : i<j) (jh : j<h) (ht : h<10) (tested : shard g c i=true)
    (notFlat : (i,j,h)∉g.flatTriangles) {k : Option Triple}
    (listed : k∈Erdos132.ResidualScreen.oldTriples g.old)
    (f : Polynomial ℤ) (monic : f.Monic) (irr : Irreducible (f.map (algebraMap ℤ ℚ)))
    (E : Polynomial ℚ →+* ℝ) (F : Polynomial ℤ →+* ZMod g.p)
    (rootE : E (f.map (algebraMap ℤ ℚ))=0) (rootF : F f=0)
    (hue : ℕ→Polynomial ℤ) (v : ℕ→ℕ→Polynomial ℤ)
    (rh : ∀ i, F (hue i)=finiteHue g i) (rv : ∀ a b,F (v a b)=finiteMatrix g c a b)
    (L : Finset ℝ) (small : L.card≤7) (scale : ℝ)
    (pin : pinEquation E hue v (i,j,h) k)
    (actual : ∀ a∈terms hue v g.old (i,j,h) k, ∃ d∈L,E (a.map (algebraMap ℤ ℚ))=scale*d) :
    ∃ z<c.sites,samePins c (frame g c (i,j,h)) k z=true := by
  have areaNZ : (frame g c (i,j,h)).area≠0 := by
    intro zero
    have mid:=List.all_eq_true.mp tested j (List.mem_range.mpr (by omega))
    have fin:=List.all_eq_true.mp mid h (List.mem_range.mpr ht)
    have flat : (i,j,h)∈g.flatTriangles := by
      simpa [if_pos ⟨ij,jh⟩,screenedTriangle,zero] using fin
    exact notFlat flat
  rcases alternatives tested ij jh ht areaNZ listed with bad|good|bad
  · have no := finite_pin g c (i,j,h) k f monic irr E F rootE rootF hue v rh rv pin
    simp_all
  · exact good
  · have no := finite_width g c (i,j,h) k f monic irr E F rootE rootF hue v rh rv L small scale actual
    simp_all

#print axioms finite_width
#print axioms finite_pin
#print axioms admitted

end Erdos132.ResidualResidues
