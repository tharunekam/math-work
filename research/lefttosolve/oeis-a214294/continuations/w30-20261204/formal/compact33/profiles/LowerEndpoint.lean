import LowerBand
import LowerTransfer

set_option maxHeartbeats 1000000

/-! Weighted two-column endpoint products. Right digits are in the reflected
order; the common inherited occupation is counted once, not forbidden.
All edge charges and all vacant physical cells are charged in Nat. -/
namespace CapDP.LowerEndpoint
open CapDP.LowerTransfer

/-- The accessor permits a compact random-access physical table, avoiding
kernel materialization of the complete decoded array at each lookup. -/
abbrev Access := Nat → Nat → Nat

def edge (t : Access) (n d : Nat) : Nat :=
  if n=0 then 0 else t n d

def fromTable (t : CapDP.LowerBand.Table) : Access := CapDP.LowerBand.edge t

theorem edge_fromTable (t : CapDP.LowerBand.Table) (n d : Nat) :
    edge (fromTable t) n d = CapDP.LowerBand.edge t n d := by
  by_cases h : n=0 <;> simp [edge,fromTable,CapDP.LowerBand.edge,h]


abbrev D := Fin 4

def low (d : D) : Bool := d.val.testBit 0
def high (d : D) : Bool := d.val.testBit 1

def Fits (f l r : D) : Prop :=
  (low l && high r)=low f ∧ (high l && low r)=high f

instance (f l r : D) : Decidable (Fits f l r) := by
  unfold Fits
  infer_instance

def charge (l r : D) : Nat :=
  (!(low l || high r)).toNat + (!(high l || low r)).toNat

inductive Pairs : List D → List D → List D → Nat → Prop
  | done : Pairs [] [] [] 0
  | step {f l r : D} {fs ls rs : List D} {c : Nat}
      (fit : Fits f l r) (tail : Pairs fs ls rs c) :
      Pairs (f::fs) (l::ls) (r::rs) (charge l r+c)

def read (t : Access) : List D → Nat → Nat × Nat
  | [], n => (n,0)
  | d::ds, n =>
    let x := edge t n d.val
    let rest := read t ds (x/32)
    (rest.1,x%32+rest.2)

theorem read_dead (t : Access) (ds : List D) : (read t ds 0).1=0 := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simpa [read,edge] using ih

def value (t : Access) (ds : List D) (root : Nat) : Nat × Nat :=
  let p := read t ds (root/32)
  (p.1,root%32+p.2)

def stepCost (t : Access) (a b : Nat) (l r : D) : Nat :=
  edge t a l.val%32 + edge t b r.val%32 + charge l r

def excluded (t : Access) : List D → Nat → Nat → Nat → Bool
  | [], a,b,_ => decide (a≠1 ∨ b≠1)
  | f::fs,a,b,budget =>
    if a=0 ∨ b=0 then true else
      (List.finRange 4).all fun l =>
        (List.finRange 4).all fun r =>
          if Fits f l r ∧ stepCost t a b l r≤budget then
            excluded t fs (edge t a l.val/32) (edge t b r.val/32)
              (budget-stepCost t a b l r)
          else true

theorem excluded_sound (t : Access) {fs ls rs : List D} {c : Nat}
    (path : Pairs fs ls rs c) {a b budget : Nat}
    (west : (read t ls a).1=1) (east : (read t rs b).1=1)
    (cost : (read t ls a).2+(read t rs b).2+c≤budget)
    (pass : excluded t fs a b budget=true) : False := by
  induction path generalizing a b budget with
  | done =>
    change a=1 at west
    change b=1 at east
    subst a
    subst b
    simp [excluded] at pass
  | @step f l r fs ls rs c fit tail ih =>
    have liveA : a≠0 := by
      intro dead
      rw [dead,read_dead] at west
      omega
    have liveB : b≠0 := by
      intro dead
      rw [dead,read_dead] at east
      omega
    have active : ¬(a=0 ∨ b=0) := by omega
    simp only [excluded,if_neg active] at pass
    have row := List.all_eq_true.mp pass l (List.mem_finRange l)
    have pair := List.all_eq_true.mp row r (List.mem_finRange r)
    simp only [read] at west east cost
    have room : stepCost t a b l r≤budget := by
      unfold stepCost
      omega
    have remain : (read t ls (edge t a l.val/32)).2+
        (read t rs (edge t b r.val/32)).2+c≤budget-stepCost t a b l r := by
      unfold stepCost
      omega
    simp only [if_pos (And.intro fit room)] at pair
    exact ih west east remain pair

def rootExcluded (t : Access) (fs : List D) (a b budget : Nat) : Bool :=
  if budget<a%32+b%32 then true else
    excluded t fs (a/32) (b/32) (budget-(a%32+b%32))

theorem root_sound (t : Access) {fs ls rs : List D} {c : Nat}
    (path : Pairs fs ls rs c) {a b budget : Nat}
    (west : (value t ls a).1=1) (east : (value t rs b).1=1)
    (cost : (value t ls a).2+(value t rs b).2+c≤budget)
    (pass : rootExcluded t fs a b budget=true) : False := by
  simp only [value] at west east cost
  have room : ¬budget<a%32+b%32 := by omega
  simp only [rootExcluded,if_neg room] at pass
  exact excluded_sound t path west east (by omega) pass

def digit (s : Seam) (r : Nat) : D :=
  let bound (a b : Bool) : a.toNat+2*b.toNat<4 := by cases a <;> cases b <;> decide
  ⟨(decide (r∈s.first)).toNat+2*(decide (r∈s.second)).toNat,bound _ _⟩

theorem digit_low (s : Seam) (r : Nat) : low (digit s r)=decide (r∈s.first) := by
  by_cases a : r∈s.first <;> by_cases b : r∈s.second <;> simp [low,digit,a,b]

theorem digit_high (s : Seam) (r : Nat) : high (digit s r)=decide (r∈s.second) := by
  by_cases a : r∈s.first <;> by_cases b : r∈s.second <;> simp [high,digit,a,b] <;> decide

theorem digit_fits {base l r : Seam} (h : Joinable base l r) (i : Nat) :
    Fits (digit base i) (digit l i) (digit r i) := by
  have h0 := Finset.ext_iff.mp h.1 i
  have h1 := Finset.ext_iff.mp h.2 i
  simp only [Finset.mem_inter] at h0 h1
  simp only [Fits,digit_low,digit_high]
  constructor
  · by_cases a : i∈l.first <;> by_cases b : i∈r.second <;> simp_all
  · by_cases a : i∈l.second <;> by_cases b : i∈r.first <;> simp_all

theorem charge_eq (l r : Seam) (i : Nat) :
    charge (digit l i) (digit r i) =
      (if i∈l.first∪r.second then 0 else 1) +
      (if i∈l.second∪r.first then 0 else 1) := by
  simp only [charge,digit_low,digit_high,Finset.mem_union]
  by_cases a : i∈l.first <;> by_cases b : i∈r.second <;>
    by_cases c : i∈l.second <;> by_cases d : i∈r.first <;> simp [a,b,c,d]

def word (s : Seam) : Nat → Nat → List D
  | 0,_ => []
  | n+1,r => digit s r :: word s n (r+1)

def holes (l r : Seam) : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,i => charge (digit l i) (digit r i)+holes l r n (i+1)

theorem sampled {base l r : Seam} (h : Joinable base l r) (n i : Nat) :
    Pairs (word base n i) (word l n i) (word r n i) (holes l r n i) := by
  induction n generalizing i with
  | zero => exact Pairs.done
  | succ n ih => exact Pairs.step (digit_fits h i) (ih (i+1))

theorem holes_sum (l r : Seam) (n i : Nat) :
    holes l r n i =
      (∑ j ∈ Finset.range n, if i+j∈l.first∪r.second then 0 else 1) +
      (∑ j ∈ Finset.range n, if i+j∈l.second∪r.first then 0 else 1) := by
  induction n generalizing i with
  | zero => simp [holes]
  | succ n ih =>
    rw [holes,charge_eq,ih,Finset.sum_range_succ',Finset.sum_range_succ']
    simp only [Nat.add_zero]
    have eq (j : Nat) : i+1+j=i+(j+1) := by omega
    simp only [eq]
    omega

private theorem missing_sum (s : Rows) (n : Nat) :
    (∑ j ∈ Finset.range n, if j∈s then 0 else 1) = (Finset.range n \ s).card := by
  classical
  have point (j : Nat) : (if j∈s then (0:Nat) else 1) = (if j∉s then 1 else 0) := by
    by_cases h : j∈s <;> simp [h]
  simp_rw [point]
  rw [←Finset.sum_filter]
  simp only [Finset.sum_const,smul_eq_mul,mul_one]
  congr 1
  ext j
  simp

theorem holes_exact (l r : Seam) (n : Nat) :
    holes l r n 0=newHoles (Finset.range n) l r := by
  rw [holes_sum]
  simp only [Nat.zero_add,missing_sum,newHoles]

/-- A capped chart must describe every physical endpoint below its cap,
with a certified lower cost. No claim about the construction of a chart
is made by this definition. -/
def Chart (t : Access) (root cap : Nat) (ds : List D) (actual : Nat) : Prop :=
  actual≤cap → (value t ds root).1=1 ∧ (value t ds root).2≤actual

def floor (root cap : Nat) : Nat :=
  if root/32=0 then cap+1 else min (root%32) (cap+1)

theorem floor_sound {t : Access} {root cap actual : Nat} {ds : List D}
    (h : Chart t root cap ds actual) : floor root cap≤actual := by
  by_cases cheap : actual≤cap
  · obtain ⟨accept,cost⟩ := h cheap
    have live : root/32≠0 := by
      intro dead
      simp only [value,dead,read_dead] at accept
      omega
    simp only [floor,if_neg live]
    simp only [value] at cost
    exact (min_le_left _ _).trans (by omega)
  · have bound : floor root cap≤cap+1 := by
      unfold floor
      split
      · exact le_rfl
      · exact min_le_right _ _
    omega

theorem physical_exclusion (t : Access) (n budget a b : Nat) (base l r : Seam)
    (join : Joinable base l r) (lc rc : Nat)
    (west : (value t (word l n 0) a).1=1)
    (east : (value t (word r n 0) b).1=1)
    (wl : (value t (word l n 0) a).2≤lc)
    (er : (value t (word r n 0) b).2≤rc)
    (cost : joinedCost (Finset.range n) l r lc rc≤budget)
    (pass : rootExcluded t (word base n 0) a b budget=true) : False := by
  apply root_sound t (sampled join n 0) west east _ pass
  rw [holes_exact]
  unfold joinedCost at cost
  omega

/-- The first pair is checked at half the total cap. Refinement budgets
come from the opposite certified floor, never from an assumed symmetry. -/
structure ClassRoots where
  firstL : Nat
  firstR : Nat
  refL : Nat
  refR : Nat

def leftBudget (q : ClassRoots) (cap : Nat) : Nat := cap-floor q.firstR (cap/2)
def rightBudget (q : ClassRoots) (cap : Nat) : Nat := cap-floor q.refL (leftBudget q cap)

def classCheck (t : Access) (q : ClassRoots) (fs : List D) (cap : Nat) : Bool :=
  if cap<floor q.firstL (cap/2)+floor q.firstR (cap/2) then true
  else if cap<floor q.refL (leftBudget q cap)+floor q.firstR (cap/2) then true
  else if cap<floor q.refL (leftBudget q cap)+floor q.refR (rightBudget q cap) then true
  else rootExcluded t fs q.refL q.refR cap

/-- Soundly consume a complete class of lower endpoint charts. The theorem
requires physical coverage of all four capped charts, not equality with a
native enumeration or an assertion about the table's provenance. -/
theorem class_exclusion (t : Access) (q : ClassRoots) (n cap : Nat)
    (base l r : Seam) (lc rc : Nat) (join : Joinable base l r)
    (hcost : joinedCost (Finset.range n) l r lc rc≤cap)
    (firstL : Chart t q.firstL (cap/2) (word l n 0) lc)
    (firstR : Chart t q.firstR (cap/2) (word r n 0) rc)
    (refL : floor q.firstL (cap/2)+floor q.firstR (cap/2)≤cap →
      Chart t q.refL (leftBudget q cap) (word l n 0) lc)
    (refR : floor q.refL (leftBudget q cap)+floor q.firstR (cap/2)≤cap →
      Chart t q.refR (rightBudget q cap) (word r n 0) rc)
    (pass : classCheck t q (word base n 0) cap=true) : False := by
  have a := floor_sound firstL
  have b := floor_sound firstR
  have cheap : lc+rc≤cap := by unfold joinedCost at hcost; omega
  have noFirst : ¬cap<floor q.firstL (cap/2)+floor q.firstR (cap/2) := by omega
  have refL' := refL (by omega)
  have a' := floor_sound refL'
  have noLeft : ¬cap<floor q.refL (leftBudget q cap)+floor q.firstR (cap/2) := by omega
  have refR' := refR (by omega)
  have b' := floor_sound refR'
  have noRight : ¬cap<floor q.refL (leftBudget q cap)+floor q.refR (rightBudget q cap) := by omega
  simp only [classCheck,if_neg noFirst,if_neg noLeft,if_neg noRight] at pass
  have leftCheap : lc≤leftBudget q cap := by unfold leftBudget; omega
  have rightCheap : rc≤rightBudget q cap := by unfold rightBudget; omega
  obtain ⟨wl,wc⟩ := refL' leftCheap
  obtain ⟨rl,rcost⟩ := refR' rightCheap
  exact physical_exclusion t n cap q.refL q.refR base l r join lc rc wl rl wc rcost hcost pass

end CapDP.LowerEndpoint
