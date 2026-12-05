module
prelude
public import Init
public import Init.Data.List.Nat.Sum

@[expose] public section
namespace Erdos41.GapCellCharge

def part (long : Bool) (d : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => (if decide (d<x)=long then x else 0)+part long d xs

private theorem partition (d : Nat) (xs : List Nat) :
    part false d xs+part true d xs=xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases e : d<x <;> simp [part,e] <;> omega

private theorem short_bound (d : Nat) (xs : List Nat) : part false d xs≤d*xs.length := by
  induction xs with
  | nil => simp [part]
  | cons x xs ih =>
    by_cases e : d<x <;> simp [part,e,Nat.mul_succ] <;> omega

/-- A cell of width H cut into at most n+1 gap portions must receive at
least half its length in portions longer than d if both 4dn and 4d fit H. -/
theorem deficient (xs : List Nat) (H d n : Nat) (whole : xs.sum=H) (pieces : xs.length≤n+1)
    (sparse : 4*(d*n)≤H) (mesh : 4*d≤H) :
    H≤2*part true d xs := by
  have short:=Nat.le_trans (short_bound d xs) (Nat.mul_le_mul_left d pieces)
  rw [Nat.mul_succ] at short
  have partitioned:=partition d xs
  omega

structure Cell where
  pairs : Nat
  points : Nat
  longLength : Nat

def countPairs (cs : List Cell) := (cs.map Cell.pairs).sum
def lengthSum (cs : List Cell) := (cs.map Cell.longLength).sum
def crossings (cs : List Cell) := (cs.map (fun c => c.pairs*c.points)).sum

/-- Every occupied cell is charged either to signed crossings or to the
long gaps crossing its predecessor. An arbitrary list of cells is allowed. -/
theorem weighted (cs : List Cell) (H K d : Nat)
    (cap : ∀ c∈cs,c.pairs≤K)
    (charge : ∀ c∈cs,4*d*c.points<H → H≤2*c.longLength) :
    H*countPairs cs≤(4*d)*crossings cs+(2*K)*lengthSum cs := by
  induction cs with
  | nil => simp [countPairs,crossings,lengthSum]
  | cons c cs ih =>
    have limit:=cap c (by simp)
    have tail_:=ih (fun u hu => cap u (List.mem_cons_of_mem c hu))
      (fun u hu => charge u (List.mem_cons_of_mem c hu))
    have amount : H*c.pairs≤(4*d)*(c.pairs*c.points)+(2*K)*c.longLength := by
      by_cases bad : 4*d*c.points<H
      · have b:=charge c (by simp) bad
        calc
          _ ≤ (2*c.longLength)*c.pairs := Nat.mul_le_mul_right _ b
          _ ≤ (2*c.longLength)*K := Nat.mul_le_mul_left _ limit
          _ = (2*K)*c.longLength := by ac_rfl
          _ ≤ _ := Nat.le_add_left ..
      · have b : H≤4*d*c.points := by omega
        calc
          _ ≤ (4*d*c.points)*c.pairs := Nat.mul_le_mul_right _ b
          _ = (4*d)*(c.pairs*c.points) := by ac_rfl
          _ ≤ _ := Nat.le_add_right ..
    change H*(c.pairs+countPairs cs)≤(4*d)*(c.pairs*c.points+crossings cs)+(2*K)*(c.longLength+lengthSum cs)
    simp only [Nat.mul_add]
    omega

/-- If the long-gap charge is at most half the available pair mass, the
same fixed signed window has to retain the remaining half. -/
theorem cheap (cs : List Cell) (H K d : Nat) (cap : ∀ c∈cs,c.pairs≤K)
    (charge : ∀ c∈cs,4*d*c.points<H → H≤2*c.longLength)
    (small : 2*((2*K)*lengthSum cs)≤H*countPairs cs) :
    H*countPairs cs≤2*((4*d)*crossings cs) := by
  have bound:=weighted cs H K d cap charge
  omega

end Erdos41.GapCellCharge
#print axioms Erdos41.GapCellCharge.deficient
#print axioms Erdos41.GapCellCharge.weighted
#print axioms Erdos41.GapCellCharge.cheap
