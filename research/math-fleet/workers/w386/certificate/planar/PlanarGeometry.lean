import PlanarSix
namespace W386Planar

/-- Twice the signed area of an ordered triangle in the integer plane. -/
def det (X Y : Point → Int) (a b c : Point) : Int :=
  (X b - X a) * (Y c - Y a) - (X c - X a) * (Y b - Y a)

def oriented (X Y : Point → Int) : Coloring := fun a b c => decide (0 < det X Y a b c)

/-- The point indexed by z is a strictly positive barycentric combination of the three
vertices. The integer weights sum to the denominator; no division or rounding occurs. -/
def StrictInterior (X Y : Point → Int) (z a b c : Point) : Prop :=
  ∃ A B C : Int, 0 < A ∧ 0 < B ∧ 0 < C ∧
    (A+B+C)*X z = A*X a + B*X b + C*X c ∧
    (A+B+C)*Y z = A*Y a + B*Y b + C*Y c

private theorem rotateDet (X Y : Point → Int) (a b c : Point) :
    det X Y b c a = det X Y a b c := by unfold det; grind

private theorem swapDet (X Y : Point → Int) (a b c : Point) :
    det X Y a c b = -det X Y a b c := by unfold det; grind

private theorem byAreas (X Y : Point → Int) (z a b c : Point)
    (side : (0 < det X Y b c z ∧ 0 < det X Y c a z ∧ 0 < det X Y a b z) ∨
       (det X Y b c z < 0 ∧ det X Y c a z < 0 ∧ det X Y a b z < 0)) :
    StrictInterior X Y z a b c := by
  let A := det X Y b c z
  let B := det X Y c a z
  let C := det X Y a b z
  have hx : (A+B+C)*X z = A*X a + B*X b + C*X c := by dsimp [A,B,C,det]; grind
  have hy : (A+B+C)*Y z = A*Y a + B*Y b + C*Y c := by dsimp [A,B,C,det]; grind
  rcases side with ⟨pa,pb,pc⟩ | ⟨na,nb,nc⟩
  · exact ⟨A,B,C,pa,pb,pc,hx,hy⟩
  · refine ⟨-A,-B,-C,by change 0 < -det X Y b c z; omega,
      by change 0 < -det X Y c a z; omega,by change 0 < -det X Y a b z; omega,?_,?_⟩
    · grind
    · grind

private theorem insideFour (X Y : Point → Int) (a b c d : Point)
    (ab : a < b) (bc : b < c) (cd : c < d)
    (gp : ∀ i j k, i < j → j < k → det X Y i j k ≠ 0) (pack : Packet (oriented X Y))
    (different : ¬ (oriented X Y a b c = oriented X Y a b d ∧
                      oriented X Y a c d = oriented X Y b c d)) :
    StrictInterior X Y b a c d ∨ StrictInterior X Y c a b d := by
  have sample := pack a b c d ab bc cd
  have ha := gp a b c ab bc
  have hb := gp a b d ab (Nat.lt_trans bc cd)
  have hc := gp a c d (Nat.lt_trans ab bc) cd
  have hd := gp b c d bc cd
  have rot1 := rotateDet X Y b c d
  have rot2 : det X Y d a b = det X Y a b d :=
    (rotateDet X Y b d a).trans (rotateDet X Y a b d)
  have rot3 : det X Y d a c = det X Y a c d :=
    (rotateDet X Y c d a).trans (rotateDet X Y a c d)
  have swap1 := swapDet X Y a b c
  have swap2 := swapDet X Y b c d
  unfold oriented at sample different
  by_cases h : (0 < det X Y a b c) = (0 < det X Y a b d)
  · right; apply byAreas; grind
  · left; apply byAreas; grind

/-- Every increasing six-tuple has a vertex strictly inside a triangle of three other
vertices whenever its planar orientation satisfies the packet and avoidance hypotheses. -/
theorem sixHasInterior (X Y : Point → Int)
    (gp : ∀ a b c, a < b → b < c → det X Y a b c ≠ 0)
    (pack : Packet (oriented X Y)) (avoids : ¬ Outcome (oriented X Y))
    (q : Fin 6 → Point) (inc : ∀ i j, i < j → q i < q j) :
    ∃ a b c d : Fin 6, a < b ∧ b < c ∧ c < d ∧
      (StrictInterior X Y (q b) (q a) (q c) (q d) ∨
       StrictInterior X Y (q c) (q a) (q b) (q d)) := by
  classical
  apply Classical.byContradiction
  intro h
  apply avoids (sixForcesOutcome q inc ?_)
  intro a b c d ab bc cd
  apply Classical.byContradiction
  intro fail
  exact h ⟨a,b,c,d,ab,bc,cd,insideFour X Y _ _ _ _ (inc _ _ ab) (inc _ _ bc)
    (inc _ _ cd) gp pack fail⟩

end W386Planar
