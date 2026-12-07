import PhysicalScore

namespace Erdos142Interval90.PhysicalScore
open FourTermInterval.GroupedMask

def low (p : Digits) (n : Nat) : Digits :=
  ⟨p.one % 2^n,p.two % 2^n,p.four % 2^n,p.eight % 2^n⟩

def high (p : Digits) (n : Nat) : Digits :=
  ⟨p.one >>> n,p.two >>> n,p.four >>> n,p.eight >>> n⟩

theorem low_at (p : Digits) (n i : Nat) (inside : i < n) : read (low p n) i = read p i := by
  simp [read,low,Nat.testBit_mod_two_pow,inside]

theorem high_at (p : Digits) (n i : Nat) : read (high p n) i = read p (n+i) := by
  simp only [read,high,Nat.testBit_shiftRight]

/-- Divide all four planes together, so each input page is copied only at its own tree depth. -/
def pages : Nat → Digits → Array Digits
  | 0,p => #[p]
  | depth+1,p =>
    let stride := 1024*2^depth
    pages depth (low p stride) ++ pages depth (high p stride)

theorem pages_size (depth : Nat) (p : Digits) : (pages depth p).size = 2^depth := by
  induction depth generalizing p with
  | zero => rfl
  | succ depth ih =>
    simp only [pages,Array.size_append,ih,Nat.pow_succ]
    omega

def slot (a : Array Digits) (q : Nat) : Digits := a[q]?.getD zero

theorem pages_at (depth : Nat) (p : Digits) (q r : Nat) (within : q < 2^depth) (lo : r < 1024) :
    read (slot (pages depth p) q) r = read p (1024*q+r) := by
  induction depth generalizing p q with
  | zero =>
    have only : q=0 := by simpa using within
    subst q
    simp [pages,slot]
  | succ depth ih =>
    let stride := 1024*2^depth
    have power : 2^(depth+1) = 2^depth*2 := Nat.pow_succ 2 depth
    change read (slot (pages depth (low p stride) ++ pages depth (high p stride)) q) r =
      read p (1024*q+r)
    by_cases small : q < 2^depth
    · have bound : q < (pages depth (low p stride)).size := by simpa only [pages_size] using small
      rw [slot,Array.getElem?_append_left bound]
      change read (slot (pages depth (low p stride)) q) r = _
      rw [ih _ q small,low_at]
      dsimp [stride]
      omega
    · have large : (pages depth (low p stride)).size ≤ q := by rw [pages_size]; omega
      rw [slot,Array.getElem?_append_right large,pages_size]
      change read (slot (pages depth (high p stride)) (q-2^depth)) r = _
      rw [ih _ (q-2^depth) (by omega),high_at]
      congr 1
      dsimp [stride]
      omega

/-- 8,192 generated pages. Each contains four 1,024-bit score planes. -/
def bank23 := pages 13 (build 23 14)

def cap23 (w : Nat) := read (slot bank23 (w/1024)) (w%1024)

theorem cap23_upper (w : Nat) (inside : w < 2^23) : Local 23 w (cap23 w) := by
  have q : w/1024 < 2^13 := by
    change w/1024 < 8192
    change w < 8388608 at inside
    omega
  have r : w%1024 < 1024 := Nat.mod_lt _ (by decide)
  have readout := pages_at 13 (build 23 14) (w/1024) (w%1024) q r
  have total : 1024*(w/1024)+(w%1024)=w := Nat.div_add_mod _ _
  change Local 23 w (read (slot (pages 13 (build 23 14)) (w/1024)) (w%1024))
  rw [readout,total]
  exact upper23 w inside

#print axioms cap23_upper
end Erdos142Interval90.PhysicalScore
