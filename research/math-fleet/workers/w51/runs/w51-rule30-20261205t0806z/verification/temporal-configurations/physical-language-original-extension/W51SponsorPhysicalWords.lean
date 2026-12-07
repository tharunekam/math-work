import W51SponsorTemporalConfigurations

/-! Two forbidden masked observations give a smaller codebook for returning
Rule 30 configurations. The restrictions hold for every physical row,
independently of its temporal behavior. The rational rate 58/23 for eastern-realizable pair histories already appears in the sponsor's Rule30EasternRealizability (PR 456). Here the masked ternary history is an injective code for returning whole-line rows. -/
namespace W51.SponsorPhysicalWords

open Ruliology.CellularAutomata
open Rule30Realization (evol)
open Rule30Jen (rule)
open W51.SponsorTemporalConfigurations (symbol signature Returns code_determines_row code)

def trit (x : Int → Bool) (t : Nat) (i : Int) := (symbol (evol x t i) (evol x t (i+1))).val

private theorem one_colors (c e : Bool) (h : (symbol c e).val=1) : c=false ∧ e=true := by
  exact (by decide : ∀ a b : Bool, (symbol a b).val=1 → a=false ∧ b=true) c e h

private theorem two_black (c e : Bool) (h : (symbol c e).val=2) : c=true := by
  exact (by decide : ∀ a b : Bool, (symbol a b).val=2 → a=true) c e h

private theorem east_stays (x : Int → Bool) (t : Nat) (i : Int) (bit : trit x t i=1) :
    evol x (t+1) (i+1)=true := by
  obtain ⟨cw,eb⟩ := one_colors _ _ bit
  change rule (evol x t (i+1-1)) (evol x t (i+1)) (evol x t (i+1+1))=true
  rw [show i+1-1=i by omega,cw,eb]
  rfl

theorem no_ten (x : Int → Bool) (t : Nat) (i : Int) (bit : trit x t i=1) :
    trit x (t+1) i≠0 := by
  unfold trit
  rw [east_stays x t i bit]
  cases evol x (t+1) i <;> decide

theorem no_one_two_one (x : Int → Bool) (t : Nat) (i : Int) (first : trit x t i=1)
    (second : trit x (t+1) i=2) : trit x (t+2) i≠1 := by
  have east := east_stays x t i first
  have center := two_black _ _ second
  have off : evol x (t+2) (i+1)=false := by
    change rule (evol x (t+1) (i+1-1)) (evol x (t+1) (i+1)) (evol x (t+1) (i+1+1))=false
    rw [show i+1-1=i by omega,center,east]
    rfl
  intro one
  have on := (one_colors _ _ one).2
  rw [off] at on
  contradiction

inductive Guard | free | afterOne | afterOneTwo deriving DecidableEq

def options : Guard → List Nat
  | .free => [0,1,2]
  | .afterOne => [1,2]
  | .afterOneTwo => [0,2]

def advance (s : Guard) (v : Nat) : Guard :=
  if v=1 then .afterOne else if s=.afterOne ∧ v=2 then .afterOneTwo else .free

def words : Nat → Guard → List (List Nat)
  | 0, _ => [[]]
  | n+1, s => (options s).flatMap fun v => (words n (advance s v)).map (v :: ·)

/-- The three counts correspond to no trailing prefix, trailing 1, or trailing 12. -/
def counts : Nat → Nat × Nat × Nat
  | 0 => (1,1,1)
  | n+1 =>
    let (a,b,c) := counts n
    (2*a+b,b+c,2*a)

def capacity (n : Nat) : Guard → Nat
  | .free => (counts n).1
  | .afterOne => (counts n).2.1
  | .afterOneTwo => (counts n).2.2

theorem words_length (n : Nat) (s : Guard) : (words n s).length=capacity n s := by
  induction n generalizing s with
  | zero => cases s <;> rfl
  | succ n ih =>
    obtain ⟨a,b,c,tuple⟩ : ∃ a b c, counts n=(a,b,c) :=
      ⟨_,_,_,rfl⟩
    cases s <;> simp [words,options,advance,List.flatMap,ih,capacity,counts,tuple] <;> omega

private def Ready (x : Int → Bool) (t : Nat) (i : Int) : Guard → Prop
  | .free => True
  | .afterOne => ∃ u, t=u+1 ∧ trit x u i=1
  | .afterOneTwo => ∃ u, t=u+2 ∧ trit x u i=1 ∧ trit x (u+1) i=2

private theorem next_ok (x : Int → Bool) (t : Nat) (i : Int) (s : Guard) (ready : Ready x t i s) :
    trit x t i∈options s ∧ Ready x (t+1) i (advance s (trit x t i)) := by
  have small : trit x t i<3 := (symbol _ _).isLt
  constructor
  · cases s with
    | free => simp [options]; omega
    | afterOne =>
      obtain ⟨u,rfl,one⟩ := ready
      have no := no_ten x u i one
      simp [options]; omega
    | afterOneTwo =>
      obtain ⟨u,rfl,one,two⟩ := ready
      have no := no_one_two_one x u i one two
      simp [options]; omega
  · unfold advance
    split
    · rename_i eq
      exact ⟨t,rfl,eq⟩
    · split
      · rename_i eq
        obtain ⟨rfl,two⟩ := eq
        obtain ⟨u,rfl,one⟩ := ready
        exact ⟨u,rfl,one,two⟩
      · trivial

def history (x : Int → Bool) (i : Int) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, t => trit x t i :: history x i n (t+1)

private theorem history_mem (x : Int → Bool) (i : Int) (n t : Nat) (s : Guard)
    (ready : Ready x t i s) : history x i n t∈words n s := by
  induction n generalizing s t with
  | zero => simp [history,words]
  | succ n ih =>
    obtain ⟨legal,step⟩ := next_ok x t i s ready
    exact List.mem_flatMap.mpr ⟨trit x t i,legal,
      List.mem_map.mpr ⟨_,ih (t+1) _ step,rfl⟩⟩

private theorem sample (x : Int → Bool) (i : Int) (n t j : Nat) (bound : j<n) :
    (history x i n t)[j]?=some (trit x (t+j) i) := by
  induction n generalizing t j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => simp [history]
    | succ j =>
      change (history x i n (t+1))[j]?=some (trit x (t+(j+1)) i)
      rw [ih (t+1) j (by omega),show t+1+j=t+(j+1) by omega]

def compressed (x : Int → Bool) (n : Nat) : Nat := (words n .free).idxOf (history x 0 n 0)

theorem compressed_lt (x : Int → Bool) (n : Nat) : compressed x n<capacity n .free := by
  rw [←words_length]
  exact List.idxOf_lt_length_of_mem (history_mem x 0 n 0 .free trivial)

theorem compressed_determines_row {x y : Int → Bool} {T p : Nat} (positive : 0<p)
    (rx : Returns x T p) (ry : Returns y T p) (eq : compressed x (T+p)=compressed y (T+p)) : x=y := by
  let n := T+p
  have u := List.getElem_idxOf (List.idxOf_lt_length_of_mem (history_mem x 0 n 0 .free trivial))
  have v := List.getElem_idxOf (List.idxOf_lt_length_of_mem (history_mem y 0 n 0 .free trivial))
  have idx : (words n .free).idxOf (history x 0 n 0)=(words n .free).idxOf (history y 0 n 0) := eq
  have hs : history x 0 n 0=history y 0 n 0 := by grind
  apply code_determines_row positive rx ry
  apply congrArg code
  funext j
  apply Fin.ext
  have e := congrArg (fun xs : List Nat => xs[j.val]?) hs
  rw [sample x 0 n 0 j.val j.isLt,sample y 0 n 0 j.val j.isLt] at e
  simpa only [Nat.zero_add,trit,signature] using Option.some.inj e

/-- A positive integer potential for the three-state word counter. -/
def weight (n : Nat) := 184*(counts n).1+121*(counts n).2.1+48*(counts n).2.2

theorem weight_step (n : Nat) : 23*weight (n+1)≤58*weight n := by
  obtain ⟨a,b,c,tuple⟩ : ∃ a b c, counts n=(a,b,c) := ⟨_,_,_,rfl⟩
  simp only [weight,counts,tuple]
  omega

theorem weight_bound (n : Nat) : 23^n*weight n≤58^n*353 := by
  induction n with
  | zero => decide
  | succ n ih =>
    calc
      23^(n+1)*weight (n+1)=23^n*(23*weight (n+1)) := by rw [Nat.pow_succ,Nat.mul_assoc]
      _≤23^n*(58*weight n) := Nat.mul_le_mul_left _ (weight_step n)
      _=58*(23^n*weight n) := Nat.mul_left_comm _ _ _
      _≤58*(58^n*353) := Nat.mul_le_mul_left _ ih
      _=58^(n+1)*353 := by rw [Nat.pow_succ,Nat.mul_comm (58^n) 58,Nat.mul_assoc]

/-- The number of codes needed for n observations grows at most as a
constant times (58/23)^n. The constant remains explicit over Nat. -/
theorem capacity_bound (n : Nat) : 23^n*(184*capacity n .free)≤58^n*353 := by
  apply Nat.le_trans (Nat.mul_le_mul_left (23^n) ?_) (weight_bound n)
  dsimp only [weight,capacity]
  omega


private def shift (x : Int → Bool) (a : Int) := fun j => x (j+a)

private theorem evolution_shift (x : Int → Bool) (a : Int) (n : Nat) :
    evol (shift x a) n=shift (evol x n) a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext j
    simp only [evol,shift,ih]
    rw [show j-1+a=j+a-1 by omega,show j+1+a=j+a+1 by omega]

private theorem shift_returns {x : Int → Bool} {T p : Nat} (back : Returns x T p) (a : Int) :
    Returns (shift x a) T p := by
  unfold Returns
  rw [evolution_shift,evolution_shift,back]

/-- Returning whole-line rows have a spatial period bounded by the three-state
masked-history capacity, with the explicit 58/23 upper rate above. -/
theorem compressed_spatial_period {x : Int → Bool} {T p : Nat} (positive : 0<p)
    (back : Returns x T p) :
    ∃ k : Nat, 0<k ∧ k≤capacity (T+p) .free ∧ ∀ i : Int, x (i+k)=x i := by
  let Row := {y : Int → Bool // Returns y T p}
  let step : Row → Row := fun y => ⟨shift y.val (-1),shift_returns y.property (-1)⟩
  let rows : Int → Row := fun a => ⟨shift x a,shift_returns back a⟩
  have chain : W51.BilateralFiniteMap.Chain step rows := by
    intro a
    apply Subtype.ext
    funext j
    change x (j+(-1)+(a+1))=x (j+a)
    congr 1
    omega
  let encode : Row → Nat := fun y => compressed y.val (T+p)
  have bounded (y : Row) : encode y<capacity (T+p) .free := compressed_lt y.val _
  have injective (y z : Row) (eq : encode y=encode z) : y=z :=
    Subtype.ext (compressed_determines_row positive y.property z.property eq)
  obtain ⟨k,pos,bound,loop⟩ := W51.BilateralFiniteMap.local_cycle chain encode _ bounded injective 0
  have walk (y : Row) (m : Nat) (j : Int) :
      (W51.BilateralFiniteMap.iter step y m).val j=y.val (j-m) := by
    induction m generalizing j with
    | zero => simp only [W51.BilateralFiniteMap.iter,Int.natCast_zero,Int.sub_zero]
    | succ m ih =>
      change (W51.BilateralFiniteMap.iter step y m).val (j+(-1))=y.val (j-↑(m+1))
      rw [ih]
      congr 1
      omega
  refine ⟨k,pos,bound,fun i => ?_⟩
  have eq := congrArg (fun y : Row => y.val (i+k)) loop
  rw [walk] at eq
  simpa only [rows,shift,Int.add_zero,Int.add_sub_cancel_right] using eq.symm

#print axioms no_ten
#print axioms no_one_two_one
#print axioms words_length
#print axioms compressed_lt
#print axioms compressed_determines_row
#print axioms weight_step
#print axioms weight_bound
#print axioms capacity_bound
#print axioms compressed_spatial_period
end W51.SponsorPhysicalWords
