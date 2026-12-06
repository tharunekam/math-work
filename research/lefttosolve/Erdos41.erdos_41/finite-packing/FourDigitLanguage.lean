module
prelude
public import FourDigitProjections

@[expose] public section
namespace Erdos41.FourDigitLanguage

open FourDigitProjections
open Direction

def residue : Direction → Nat
  | .first => 0 | .diagonal => 1 | .steep => 2 | .last => 3

def mark (d : Direction) (p : Point) := 4*project d p+residue d
def number (p : Point) :=
  4^(mark first p)+4^(mark diagonal p)+4^(mark steep p)+4^(mark last p)

def bit (e k : Nat) := if k=e then 1 else 0

def digit (p : Point) (k : Nat) :=
  bit (mark first p) k+bit (mark diagonal p) k+
  bit (mark steep p) k+bit (mark last p) k

private theorem mark_le (d : Direction) (p : Point) : mark d p≤mark last p := by
  cases p with | mk x y =>
    cases d <;> simp [mark,project,residue] <;> omega

private theorem mark_agrees (c d : Direction) (p : Point) (v : Nat) :
    (4*v+residue d=mark c p) ↔ (d=c ∧ project d p=v) := by
  cases c <;> cases d <;> simp [mark,residue] <;> omega

private theorem at_residue (p : Point) (d : Direction) (v : Nat) :
    digit p (4*v+residue d) = if project d p=v then 1 else 0 := by
  cases d <;> simp [digit,bit,mark_agrees]

private theorem one_digit (p : Point) (k : Nat) : digit p k≤1 := by
  have m := Nat.mod_lt k (by decide : 0<4)
  have div := Nat.mod_add_div k 4
  have bounded (d : Direction) (hd : k%4=residue d) : digit p k≤1 := by
    have ne : k=4*(k/4)+residue d := by omega
    rw [ne,at_residue]
    split <;> decide
  have choices : k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 := by omega
  rcases choices with h | h | h | h
  · exact bounded first h
  · exact bounded diagonal h
  · exact bounded steep h
  · exact bounded last h

def horner : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0+4*horner n (fun k=>f (k+1))

private theorem hor_add (n : Nat) (f g : Nat → Nat) :
    horner n (fun k=>f k+g k)=horner n f+horner n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [horner]
    rw [ih (fun k=>f (k+1)) (fun k=>g (k+1))]
    omega

private theorem hor_zero (n : Nat) : horner n (fun _=>0)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [horner,ih]

private theorem hor_bit (n e : Nat) : horner n (bit e) = if e<n then 4^e else 0 := by
  induction n generalizing e with
  | zero => simp [horner]
  | succ n ih =>
    cases e with
    | zero =>
      simp [horner,hor_zero,bit]
    | succ e =>
      have z : (fun k=>bit (e+1) (k+1))=bit e := by funext k; simp [bit]
      simp only [horner,z,ih,Nat.succ_lt_succ_iff]
      have bz : bit (e+1) 0=0 := by simp [bit]
      rw [bz]
      split <;> simp_all [Nat.pow_succ,Nat.mul_comm]

private theorem hor_unique (n : Nat) (f g : Nat → Nat)
    (hf : ∀ k, k<n → f k<4) (hg : ∀ k, k<n → g k<4)
    (same : horner n f=horner n g) : ∀ k, k<n → f k=g k := by
  induction n generalizing f g with
  | zero => intro k hk; omega
  | succ n ih =>
    have f0:=hf 0 (Nat.zero_lt_succ n)
    have g0:=hg 0 (Nat.zero_lt_succ n)
    change f 0+4*horner n (fun k=>f (k+1))=g 0+4*horner n (fun k=>g (k+1)) at same
    have h0 : f 0=g 0 := by omega
    have hn : horner n (fun k=>f (k+1))=horner n (fun k=>g (k+1)) := by omega
    intro k hk
    cases k with
    | zero => exact h0
    | succ k => exact ih _ _ (fun j hj=>hf _ (by omega)) (fun j hj=>hg _ (by omega)) hn k (by omega)

private theorem hor_point (p : Point) (n : Nat) (large : mark last p<n) :
    horner n (digit p)=number p := by
  have each (d) : mark d p<n := Nat.lt_of_le_of_lt (mark_le d p) large
  change horner n (fun k=>(bit (mark first p) k+bit (mark diagonal p) k+
    bit (mark steep p) k)+bit (mark last p) k)=_
  simp only [hor_add,hor_bit,each,if_true,number]

def histogram : List Point → Nat → Nat
  | [], _ => 0
  | p::xs,k => digit p k+histogram xs k

private theorem hist_bound (xs : List Point) (k : Nat) : histogram xs k≤xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons p xs ih =>
    have d:=one_digit p k
    simp only [histogram,List.length_cons]
    omega

private theorem hist_at (xs : List Point) (d : Direction) (v : Nat) :
    histogram xs (4*v+residue d)=(xs.map (project d)).count v := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [histogram,at_residue,ih,List.map_cons,List.count_cons]
    by_cases eq : project d p=v <;> simp_all [Nat.add_comm]

def support : List Point → Nat
  | [] => 0
  | p::xs => max (mark last p) (support xs)

private theorem value_hist (xs : List Point) (n : Nat) (large : support xs<n) :
    horner n (histogram xs)=(xs.map number).sum := by
  induction xs with
  | nil => exact hor_zero n
  | cons p xs ih =>
    have hp : mark last p < n := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) large
    have ht : support xs < n := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) large
    change horner n (fun k=>digit p k+histogram xs k)=number p+(xs.map number).sum
    rw [hor_add,hor_point _ _ hp,ih ht]

/-- Equal sums of at most three values of the quadratic-log language determine
the entire unordered list of parameter pairs. -/
theorem sum_unique (xs ys : List Point) (hx : xs.length≤3) (hy : ys.length≤3)
    (sum : (xs.map number).sum=(ys.map number).sum) : xs.Perm ys := by
  apply recover xs ys hx
  intro d
  apply List.perm_iff_count.mpr
  intro v
  let k:=4*v+residue d
  let n:=1+support xs+support ys+k
  have sx : support xs<n := by dsimp [n]; omega
  have sy : support ys<n := by dsimp [n]; omega
  have sk : k<n := by dsimp [n]; omega
  have eq : horner n (histogram xs)=horner n (histogram ys) := by
    rw [value_hist xs n sx,value_hist ys n sy,sum]
  have same:=hor_unique n _ _ (fun j _=>by have h:=hist_bound xs j; omega)
    (fun j _=>by have h:=hist_bound ys j; omega) eq k sk
  simpa only [k,hist_at] using same

end Erdos41.FourDigitLanguage
#print axioms Erdos41.FourDigitLanguage.sum_unique
