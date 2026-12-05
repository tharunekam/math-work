prelude
import Init.Data.Bool
import Init.Data.List.Nat.Range
import Init.Data.Nat.Bitwise.Basic
import Init.Omega

namespace W163.FiniteSix

/-- The bit at column j of row i colours the translate of {0,i,j}.
    Arguments are in increasing order. -/
def colour (rows : Array Nat) (a b c : Nat) : Bool :=
  (rows.getD (b - a) 0).testBit (c - a)

def oddFace (rows : Array Nat) (a b c d : Nat) : Bool :=
  (colour rows a b c ^^ colour rows a b d) ^^
  (colour rows a c d ^^ colour rows b c d)

/-- The ten tetrahedra through the first of six points. -/
def hit (q : Nat → Nat → Nat → Bool) (a b c d e : Nat) : Bool :=
  q a b c || ((q a b d || q a c d || q b c d) ||
    (q a b e || q a c e || q a d e || q b c e || q b d e || q c d e))

def above (n a : Nat) (f : Nat → Bool) : Bool :=
  (List.range' (a + 1) (n - (a + 1))).all f

theorem above_at {n a b : Nat} {f : Nat → Bool} (h : above n a f = true)
    (hab : a < b) (hbn : b < n) : f b = true := by
  apply List.all_eq_true.mp h b
  apply List.mem_range'_1.mpr
  omega

/-- Prune an extension as soon as its already selected vertices contain a hit. -/
def checkAt (n : Nat) (q : Nat → Nat → Nat → Bool) (a : Nat) : Bool :=
  above n a fun b => above n b fun c =>
    q a b c || (above n c fun d =>
      (q a b d || q a c d || q b c d) || (above n d fun e =>
        q a b e || q a c e || q a d e || q b c e || q b d e || q c d e))

theorem checkAt_sound {n a b c d e : Nat} {q : Nat → Nat → Nat → Bool}
    (h : checkAt n q a = true) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hde : d < e) (hen : e < n) : hit q a b c d e = true := by
  have hb := above_at h hab (by omega)
  have hc := above_at hb hbc (by omega)
  unfold hit
  apply Bool.or_eq_true_iff.mpr
  rcases Bool.or_eq_true_iff.mp hc with done | cont
  · exact Or.inl done
  right
  have hd := above_at cont hcd (by omega)
  apply Bool.or_eq_true_iff.mpr
  rcases Bool.or_eq_true_iff.mp hd with done | cont
  · exact Or.inl done
  exact Or.inr (above_at cont hde hen)

theorem face_add (rows : Array Nat) (s a b c d : Nat) :
    oddFace rows (s+a) (s+b) (s+c) (s+d) = oddFace rows a b c d := by
  simp [oddFace, colour, Nat.add_sub_add_left]

theorem hit_add (rows : Array Nat) (s a b c d e : Nat) :
    hit (oddFace rows s) (s+a) (s+b) (s+c) (s+d) (s+e) =
    hit (oddFace rows 0) a b c d e := by
  have heq (x y z : Nat) :
      oddFace rows s (s+x) (s+y) (s+z) = oddFace rows 0 x y z := by
    simpa using face_add rows s 0 x y z
  simp only [hit, heq]

theorem ordered_of_anchored (n : Nat) (rows : Array Nat)
    (verified : above n 0 (checkAt n (oddFace rows 0)) = true)
    (v a b c d e : Nat) (hva : v < a) (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hde : d < e) (hen : e < n) :
    hit (oddFace rows v) a b c d e = true := by
  have root := above_at verified (b := a-v) (by omega) (by omega)
  have ht := checkAt_sound (b := b-v) (c := c-v) (d := d-v) (e := e-v)
    root (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [← hit_add rows v] at ht
  simpa only [show v+(a-v)=a by omega, show v+(b-v)=b by omega,
    show v+(c-v)=c by omega, show v+(d-v)=d by omega, show v+(e-v)=e by omega] using ht

end W163.FiniteSix

#print axioms W163.FiniteSix.ordered_of_anchored
