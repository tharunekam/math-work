import BoundedRules

namespace W241Bounds.OrderedRun

open W40Coloring

/-- Two equal outer triples of an ordered packet force both interior triples. -/
theorem fill {h : Coloring} (packet : Packet h) {s : Bool} {a b c d : Point}
    (ab : a < b) (bc : b < c) (cd : c < d)
    (left : h a b c = s) (right : h b c d = s) :
    h a b d = s ∧ h a c d = s := by
  rcases packet a b c d ab bc cd with ⟨u, v⟩ | ⟨u, v⟩ | ⟨u, v⟩
  · exact ⟨u.symm.trans left, v.symm.trans (u.symm.trans left)⟩
  · exact ⟨u.symm.trans left, v.trans right⟩
  · exact ⟨u.trans (v.trans right), v.trans right⟩

/-- On a strictly increasing sequence of any finite length, knowing the common
color of consecutive triples determines the color of every ordered triple. -/
theorem allTriples_of_adjacent {h : Coloring} (packet : Packet h) (s : Bool)
    (n : Nat) (point : Nat → Point)
    (increasing : ∀ i j, i < j → j < n → point i < point j)
    (adjacent : ∀ i, i + 2 < n → h (point i) (point (i + 1)) (point (i + 2)) = s)
    (i j k : Nat) (ij : i < j) (jk : j < k) (bounded : k < n) :
    h (point i) (point j) (point k) = s := by
  have bySpan : ∀ d i j k : Nat, k - i = d → i < j → j < k → k < n →
      h (point i) (point j) (point k) = s := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d smaller =>
      intro i j k span ij jk kn
      by_cases first : j = i + 1
      · subst j
        by_cases last : k = i + 2
        · subst k
          exact adjacent i kn
        · have between : i + 2 < k := by omega
          have left := adjacent i (by omega)
          have right := smaller (k - (i + 1)) (by omega)
            (i + 1) (i + 2) k rfl (by omega) between kn
          exact (fill packet (increasing i (i + 1) (by omega) (by omega))
            (increasing (i + 1) (i + 2) (by omega) (by omega))
            (increasing (i + 2) k between kn) left right).1
      · have between : i + 1 < j := by omega
        have left := smaller (j - i) (by omega)
          i (i + 1) j rfl (by omega) between (by omega)
        have right := smaller (k - (i + 1)) (by omega)
          (i + 1) j k rfl between jk kn
        exact (fill packet (increasing i (i + 1) (by omega) (by omega))
          (increasing (i + 1) j between (by omega))
          (increasing j k jk kn) left right).2
  exact bySpan (k - i) i j k rfl ij jk bounded

/-- Out-of-range entries are immaterial, since every use is bounded by the length. -/
def entry (points : List Point) (i : Nat) : Point := (points[i]?).getD 0

def OrderedMonochromatic (h : Coloring) (s : Bool) (points : List Point) : Prop :=
  (∀ i j, i < j → j < points.length → entry points i < entry points j) ∧
  ∀ i j k, i < j → j < k → k < points.length →
    h (entry points i) (entry points j) (entry points k) = s

theorem ordered_of_steps {h : Coloring} {s : Bool} {points : List Point}
    (packet : Packet h)
    (steps : ∀ i, i + 1 < points.length → entry points i < entry points (i + 1))
    (triples : ∀ i, i + 2 < points.length →
      h (entry points i) (entry points (i + 1)) (entry points (i + 2)) = s) :
    OrderedMonochromatic h s points := by
  have increasing : ∀ i j, i < j → j < points.length → entry points i < entry points j := by
    intro i j
    induction j with
    | zero =>
      intro hij
      omega
    | succ j prev =>
      intro hij bound
      by_cases last : i = j
      · subst i
        exact steps j bound
      · exact Nat.lt_trans (prev (by omega) (by omega)) (steps j bound)
  exact ⟨increasing, allTriples_of_adjacent packet s points.length (entry points) increasing triples⟩

private theorem run3 {h : Coloring} {s : Bool} (hp : Packet h) {a b c : Point}
    (ab : a < b) (bc : b < c)
    (habc : h a b c = s) :
    OrderedMonochromatic h s [a, b, c] := by
  apply ordered_of_steps hp
  · intro i bound
    have room : i + 1 < 3 := bound
    have positions : i = 0 ∨ i = 1 := by omega
    rcases positions with rfl | rfl
    · exact ab
    · exact bc
  · intro i bound
    have room : i + 2 < 3 := bound
    have hi : i = 0 := by omega
    subst i
    exact habc

private theorem run4 {h : Coloring} {s : Bool} (hp : Packet h) {a b c d : Point}
    (ab : a < b) (bc : b < c) (cd : c < d)
    (habc : h a b c = s) (hbcd : h b c d = s) :
    OrderedMonochromatic h s [a, b, c, d] := by
  apply ordered_of_steps hp
  · intro i bound
    have room : i + 1 < 4 := bound
    have positions : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases positions with rfl | rfl | rfl
    · exact ab
    · exact bc
    · exact cd
  · intro i bound
    have room : i + 2 < 4 := bound
    have positions : i = 0 ∨ i = 1 := by omega
    rcases positions with rfl | rfl
    · exact habc
    · exact hbcd

private theorem run5 {h : Coloring} {s : Bool} (hp : Packet h) {a b c d e : Point}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e)
    (habc : h a b c = s) (hbcd : h b c d = s) (hcde : h c d e = s) :
    OrderedMonochromatic h s [a, b, c, d, e] := by
  apply ordered_of_steps hp
  · intro i bound
    have room : i + 1 < 5 := bound
    have positions : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases positions with rfl | rfl | rfl | rfl
    · exact ab
    · exact bc
    · exact cd
    · exact de
  · intro i bound
    have room : i + 2 < 5 := bound
    have positions : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases positions with rfl | rfl | rfl
    · exact habc
    · exact hbcd
    · exact hcde

private theorem run6 {h : Coloring} {s : Bool} (hp : Packet h) {a b c d e f : Point}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (ef : e < f)
    (habc : h a b c = s) (hbcd : h b c d = s) (hcde : h c d e = s) (hdef : h d e f = s) :
    OrderedMonochromatic h s [a, b, c, d, e, f] := by
  apply ordered_of_steps hp
  · intro i bound
    have room : i + 1 < 6 := bound
    have positions : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases positions with rfl | rfl | rfl | rfl | rfl
    · exact ab
    · exact bc
    · exact cd
    · exact de
    · exact ef
  · intro i bound
    have room : i + 2 < 6 := bound
    have positions : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases positions with rfl | rfl | rfl | rfl
    · exact habc
    · exact hbcd
    · exact hcde
    · exact hdef

def Joined (h : Coloring) (falseLength trueLength bound : Nat) : Prop :=
  ∃ (a b : Point) (xs ys : List Point),
    xs.length = falseLength ∧ ys.length = trueLength ∧
    xs.head? = some a ∧ ys.head? = some a ∧ xs.getLast? = some b ∧ ys.getLast? = some b ∧
    b.val - a.val ≤ bound ∧ OrderedMonochromatic h false xs ∧ OrderedMonochromatic h true ys

/-- The bounded clause outcome yields joined sets monochromatic on *every* triple,
with their first and last entries serving as common endpoints. -/
theorem joined_of_outcome {h : Coloring} (hp : Packet h)
    (noTrue : ∀ xs : List Point, xs.length = 5 → ¬ OrderedMonochromatic h true xs)
    (noFalse : ∀ xs : List Point, xs.length = 6 → ¬ OrderedMonochromatic h false xs)
    (outcome : Outcome h) : Joined h 4 4 11 ∨ Joined h 5 3 12 := by
  rcases outcome with onlyTrue | onlyFalse | four | five
  · obtain ⟨a,b,c,d,e,ab,bc,cd,de,abc,bcd,cde⟩ := onlyTrue
    exact False.elim (noTrue [a,b,c,d,e] rfl (run5 hp ab bc cd de abc bcd cde))
  · obtain ⟨a,b,c,d,e,f,ab,bc,cd,de,ef,abc,bcd,cde,def'⟩ := onlyFalse
    exact False.elim (noFalse [a,b,c,d,e,f] rfl (run6 hp ab bc cd de ef abc bcd cde def'))
  · obtain ⟨a,b,x,y,u,v,span,ax,xy,yb,au,uv,vb,axy,xyb,auv,uvb⟩ := four
    exact Or.inl ⟨a,b,[a,u,v,b],[a,x,y,b],rfl,rfl,rfl,rfl,rfl,rfl,span,
      run4 hp au uv vb auv uvb, run4 hp ax xy yb axy xyb⟩
  · obtain ⟨a,b,x,u,v,w,span,ax,xb,au,uv,vw,wb,axb,auv,uvw,vwb⟩ := five
    exact Or.inr ⟨a,b,[a,u,v,w,b],[a,x,b],rfl,rfl,rfl,rfl,rfl,rfl,span,
      run5 hp au uv vw wb auv uvw vwb, run3 hp ax xb axb⟩

#print axioms allTriples_of_adjacent
#print axioms joined_of_outcome

end W241Bounds.OrderedRun
