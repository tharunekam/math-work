import Init

namespace Erdos132.FourPointScaleSharp

def squareDistance (a b : Int × Int) : Int :=
  (a.1-b.1)^2+(a.2-b.2)^2

/-- The two opposite pairs on perpendicular axes realize three squared
distances. The six entries list all unordered pairs of the four sites. -/
theorem axial_distances (m : Int) :
    let a : Int × Int := (m,0)
    let b : Int × Int := (-m,0)
    let c : Int × Int := (0,1)
    let d : Int × Int := (0,-1)
    (squareDistance a b,squareDistance a c,squareDistance a d,
     squareDistance b c,squareDistance b d,squareDistance c d) =
    (4*m^2,m^2+1,m^2+1,m^2+1,m^2+1,4) := by
  dsimp [squareDistance]
  grind

/-- For every k, place the outer pair at distance m=4(k+1) from the
origin. Both successive squared-length ratios exceed (2-1/(k+1))².
The inequalities are cleared of denominators, so the checker needs only Init. -/
theorem sharp_spacing (k : Nat) :
    let n := k+1
    let m := 4*n
    (2*n-1)^2*4 < n^2*(m^2+1) ∧
    (2*n-1)^2*(m^2+1) < n^2*(4*m^2) := by
  dsimp
  have odd : 2*(k+1)-1=2*k+1 := by omega
  rw [odd]
  have first : (2*k+1)^2*4+(16*k^4+64*k^3+81*k^2+50*k)+13 =
      (k+1)^2*((4*(k+1))^2+1) := by grind
  have second : (2*k+1)^2*((4*(k+1))^2+1)+(64*k^3+172*k^2+156*k)+47 =
      (k+1)^2*(4*(4*(k+1))^2) := by grind
  constructor <;> omega

end Erdos132.FourPointScaleSharp

#print axioms Erdos132.FourPointScaleSharp.axial_distances
#print axioms Erdos132.FourPointScaleSharp.sharp_spacing
