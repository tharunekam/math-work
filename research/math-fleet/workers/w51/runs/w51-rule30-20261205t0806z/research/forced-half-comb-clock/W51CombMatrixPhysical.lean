import W51CombMatrixTiles

namespace W51.CombMatrix
open W51.CanonicalComb W51.Rule30Line

private theorem agree_west (q t : Nat) :
    model t (((7*q:Nat):Int)-t-1)=gateA t ∧ model t (((7*q:Nat):Int)-t-2)=gateB t := by
  constructor
  · simp only [model,gateA,ether,show (-(((7*q:Nat):Int)-t-1)-1)%7=(t:Int)%7 by omega]
  · simp only [model,gateB,ether,show (-(((7*q:Nat):Int)-t-2)-1)%7=((t:Int)+1)%7 by omega]

/-- Until a western disturbance reaches the forcing wall, its leading strip
has two exterior inputs from the untouched ether. Width and tail are arbitrary. -/
theorem geometric_front (width : Nat) (f : Nat → Nat → Bool) (lawF : Front width f)
    (u : Nat → Nat → Bool) (law : Law u) (q : Nat)
    (near : ∀ j<7*q, u 0 j=seed q j)
    (tail : ∀ j<width, u 0 (7*q+j)=f 0 j)
    (t : Nat) (before_cut : t≤7*q) (j : Nat) (small : j<width) :
    extend u t (((7*q:Nat):Int)-t+j)=f t j := by
  induction t generalizing j with
  | zero =>
    rw [show ((7*q:Nat):Int)-(0:Nat)+(j:Int)=((7*q+j:Nat):Int) by omega,extend_nat]
    exact tail j small
  | succ t ih =>
    let edge : Int := ((7*q:Nat):Int)-t
    have pre (k : Int) (h : -2≤k) (hk : k<width) : extend u t (edge+k)=sample f t k := by
      by_cases neg : k<0
      · have hphase := before u law (7*q) (fun r h => (near r h).trans (seed_prefix q r h))
          t (edge+k) (by dsimp [edge];omega)
        have cases : k= -2 ∨ k= -1 := by omega
        rcases cases with eq | eq <;> subst k
        · exact hphase.trans (agree_west q t).2
        · exact hphase.trans (agree_west q t).1
      · have cast : (k.toNat:Int)=k := by omega
        have hcell := ih (by omega) k.toNat (by omega)
        have val : extend u t (edge+k)=f t k.toNat := by simpa only [edge,cast] using hcell
        simpa only [sample,if_neg (show k≠ -2 by omega),if_neg (show k≠ -1 by omega)] using val
    let z := edge-1+(j:Int)
    rw [show ((7*q:Nat):Int)-(t+1:Nat)+(j:Int)=z by dsimp [edge,z];omega,
      extend_rule u law t z (by dsimp [edge,z];omega),lawF t j small]
    rw [show z+1=edge+(j:Int) by dsimp [z];omega,
      show z-1=edge+((j:Int)-2) by dsimp [z];omega,
      show z=edge+((j:Int)-1) by dsimp [z];omega,
      pre (j:Int) (by omega) (by omega),pre ((j:Int)-1) (by omega) (by omega),
      pre ((j:Int)-2) (by omega) (by omega)] <;>
      simp only [sample,if_neg (show (j:Int)≠ -2 by omega),if_neg (show (j:Int)≠ -1 by omega)]

theorem geometric_join (m : Tape) (ok : Accepted m) (q : Nat) (u : Nat → Nat → Bool)
    (hu : Law u) (near : ∀ j<7*q,u 0 j=seed q j)
    (tail : ∀ j<m.width,u 0 (7*q+j)=m.initial.testBit j)
    (j : Nat) (bound : j<m.width) : u (7*q) j=view m (7*q) j := by
  have fit (k : Nat) (hk : k<m.width) := (tail k hk).trans (view_zero m ok k hk).symm
  simpa only [Int.sub_self,Int.zero_add,extend_nat] using
    geometric_front m.width (view m) (view_front m ok) u hu q near fit (7*q) (Nat.le_refl _) j bound

def black (m : Tape) (n : Nat) := if n%2=0 then m.odd else m.even
def white (m : Tape) (n : Nat) := if n%2=0 then m.even else m.odd

private theorem clock_read (m : Tape) (ok : Accepted m) (t n : Nat) :
    (black m n).testBit (t%m.period)=clock (t+n) ∧
    (white m n).testBit (t%m.period)= !(clock (t+n)) := by
  have ge := ok.1
  have div28 : 28 ∣ m.period := Nat.dvd_of_mod_eq_zero ok.2.1
  have dvd : 2 ∣ m.period := Nat.dvd_trans (by decide : 2 ∣ 28) div28
  have s : t%m.period<m.period := Nat.mod_lt _ (by omega)
  have rem := Nat.mod_mod_of_dvd t dvd
  have o := tiled_bit (by decide) ok.2.2.2.2.2.1 _ s
  have e := tiled_bit (by decide) ok.2.2.2.2.2.2.1 _ s
  rw [rem] at o e
  by_cases even : n%2=0 <;> by_cases phase : t%2=0
  · have h : (t+n)%2=0 := by omega
    simpa only [black,white,if_pos even,phase,clock,h] using And.intro o e
  · have h : (t+n)%2=1 := by omega
    simpa only [black,white,if_pos even,show t%2=1 by omega,clock,h] using And.intro o e
  · have h : (t+n)%2=1 := by omega
    simpa only [black,white,if_neg even,phase,clock,h] using And.intro e o
  · have h : (t+n)%2=0 := by omega
    simpa only [black,white,if_neg even,show t%2=1 by omega,clock,h] using And.intro e o

private theorem cut_read (m : Tape) (ok : Accepted m) (q : Nat) :
    m.cuts.testBit ((7*q)%m.period)=true := by
  have ge := ok.1
  have d : 7 ∣ m.period := Nat.dvd_trans (by decide : 7 ∣ 28) (Nat.dvd_of_mod_eq_zero ok.2.1)
  have e := tiled_bit (by decide) ok.2.2.2.2.2.2.2.1 ((7*q)%m.period) (Nat.mod_lt _ (by omega))
  rw [Nat.mod_mod_of_dvd (7*q) d,show (7*q)%7=0 by omega] at e
  exact e

def nextCols (wall : Nat) : List Nat → List Nat
  | a::b::xs => (b ^^^ (a ||| wall)) :: nextCols a (b::xs)
  | _ => []

private theorem next_length (w : Nat) (xs : List Nat) : (nextCols w xs).length=xs.length-1 := by
  induction xs generalizing w with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b tail =>
      change (nextCols a (b::tail)).length+1=(b::tail).length
      rw [ih] <;> simp

private theorem next_get (w : Nat) (xs : List Nat) (j : Nat) (inside : j+1<xs.length) :
    (nextCols w xs).getD j 0 =
      xs.getD (j+1) 0 ^^^ (xs.getD j 0 ||| if j=0 then w else xs.getD (j-1) 0) := by
  induction j generalizing w xs with
  | zero =>
    cases xs with
    | nil => simp at inside
    | cons a tail =>
      cases tail with
      | nil => simp at inside
      | cons b rem => rfl
  | succ j ih =>
    cases xs with
    | nil => simp at inside
    | cons a tail =>
      cases tail with
      | nil => simp at inside
      | cons b rem =>
        have h := ih a (b::rem) (by simp at inside ⊢ <;> omega)
        cases j <;> exact h

def sweep (m : Tape) : Nat → List Nat × Nat
  | 0 => (m.cells,m.cuts)
  | n+1 =>
    let p := sweep m n
    (nextCols (black m n) p.1,p.2 &&& (white m n ||| p.1.headD 0))

private theorem sweep_len (m : Tape) (ok : Accepted m) (n : Nat) :
    (sweep m n).1.length=m.width-n := by
  induction n with
  | zero => exact ok.2.2.1.symm
  | succ n ih =>
    change (nextCols _ (sweep m n).1).length=_
    rw [next_length,ih]
    omega

private theorem head_zero (xs : List Nat) : xs.headD 0=xs.getD 0 0 := by cases xs <;> rfl

theorem sweep_cells (m : Tape) (ok : Accepted m) (q : Nat) (u : Nat → Nat → Bool) (hu : Law u)
    (fit : ∀ j<m.width,u (7*q) j=view m (7*q) j) (n j : Nat) (room : n+j<m.width) :
    ((sweep m n).1.getD j 0).testBit ((7*q)%m.period)=u (7*q+n) j := by
  induction n generalizing j with
  | zero => exact (fit j (by omega)).symm
  | succ n ih =>
    change ((nextCols (black m n) (sweep m n).1).getD j 0).testBit _ = _
    rw [next_get _ _ j (by rw [sweep_len m ok];omega),Nat.testBit_xor,Nat.testBit_or,Nat.add_succ,
      ih (j+1) (by omega),ih j (by omega)]
    have wr := (clock_read m ok (7*q) n).1
    cases j with
    | zero =>
      rw [hu.1]
      change (_ ^^ (_ || (black m n).testBit _)) = _
      rw [wr]
      cases u (7*q+n) 1 <;> cases u (7*q+n) 0 <;> cases clock (7*q+n) <;> rfl
    | succ j =>
      rw [hu.2]
      change (_ ^^ (_ || ((sweep m n).1.getD j 0).testBit _)) = _
      rw [ih j (by omega)]
      cases u (7*q+n) (j+2) <;> cases u (7*q+n) (j+1) <;> cases u (7*q+n) j <;> rfl

private theorem remaining_bit (t : Nat) (b : Bool) :
    ((!clock t) || b)=true ↔ ¬ (clock t=true ∧ b=clock (t+1)) := by
  by_cases even : t%2=0
  · have e : clock t=false := decide_eq_false (by omega)
    rw [e]
    cases b <;> simp
  · have e : clock t=true := decide_eq_true (by omega)
    have next : clock (t+1)=false := decide_eq_false (by omega)
    rw [e,next]
    cases b <;> decide

theorem sweep_avoidance (m : Tape) (ok : Accepted m) (q : Nat) (u : Nat → Nat → Bool) (hu : Law u)
    (fit : ∀ j<m.width,u (7*q) j=view m (7*q) j) (n : Nat) (bound : n≤m.width) :
    (sweep m n).2.testBit ((7*q)%m.period)=true ↔ ∀ k<n, ¬Hit u (7*q+k) := by
  induction n with
  | zero => simp only [sweep,cut_read m ok q];simp
  | succ n ih =>
    change ((sweep m n).2 &&& (white m n ||| _)).testBit _=true ↔ _
    rw [Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true_iff,ih (by omega),
      (clock_read m ok (7*q) n).2,head_zero,sweep_cells m ok q u hu fit n 0 (by omega),remaining_bit]
    constructor
    · rintro ⟨early,last⟩ k hk
      by_cases eq : k=n
      · simpa only [eq] using last
      · exact early k (by omega)
    · intro all
      exact ⟨fun k hk => all k (by omega),all n (by omega)⟩

#print axioms geometric_join
#print axioms sweep_cells
#print axioms sweep_avoidance
end W51.CombMatrix
