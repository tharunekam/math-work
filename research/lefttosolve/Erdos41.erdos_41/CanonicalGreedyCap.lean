module
prelude
public import FrontierGreedyGrowth
public import FrontierMaximalPath

@[expose] public section
namespace Erdos41.CanonicalGreedyCap
open FrontierCanonicalPath FrontierViability
open FrontierGreedyGrowth (row pick)

def offset (M : Nat) := 3*M+1
def stride (M : Nat) := 3*offset M+1
def price (D M : Nat) := offset M+stride M*D

/-- An infinite cubic source gives viability after every fixed greedyRow of
bounded numerical diameter, at a cap independent of the greedyRow length. -/
theorem graft_viable (D M E depth : Nat) (a : Nat → Nat)
    (up : ∀i j,i<j → a i<a j) (cap : ∀i,a i≤D*(i+1)^3)
    (uniq : PrefixTransplant.B3 (fun z => ∃i,a i=z))
    (base : List Nat) (seed : Nat) (mem : seed∈base)
    (valid : PrefixTransplant.B3 (fun z => z∈base)) (bound : ∀z∈base,z≤M)
    (budget : price D M≤E) : Viable (fun k => E*k^3) depth base := by
  let P := PrefixTransplant.Graft (fun z => z∈base) (fun z => ∃i,a i=z) (offset M) (stride M)
  let f := fun i => offset M+stride M*a i
  have u : PrefixTransplant.B3 P := PrefixTransplant.graft_B3 valid uniq seed (a 0)
    mem ⟨0,rfl⟩ bound (by unfold offset; omega) (by unfold stride; omega)
  have sp : 0<stride M := by unfold stride; omega
  apply FrontierMaximalPath.tail_viable u _ depth base f (fun z hz => Or.inl hz)
      (fun i => Or.inr ⟨a i,⟨i,rfl⟩,rfl⟩)
  · intro z hz
    have h := bound z hz
    dsimp [f,offset]
    omega
  · intro i j h
    have h' := Nat.mul_lt_mul_of_pos_left (up i j h) sp
    dsimp [f]
    omega
  · intro i
    have le := Nat.mul_le_mul_left (stride M) (cap i)
    have one : 1≤(i+1)^3 := Nat.succ_le_of_lt (Nat.pow_pos (by omega))
    have off := Nat.le_mul_of_pos_right (offset M) one
    have bigger := Nat.pow_le_pow_left (show i+1≤depth+i+1 by omega) 3
    calc
      f i ≤ offset M*(i+1)^3 + stride M*(D*(i+1)^3) := by dsimp [f]; omega
      _ = price D M*(i+1)^3 := by rw [price,Nat.add_mul,Nat.mul_assoc]
      _ ≤ E*(depth+i+1)^3 := Nat.mul_le_mul budget bigger

def greedyRow : Nat → List Nat
  | 0 => []
  | k+1 => FrontierGreedyGrowth.value k::greedyRow k

private theorem row_eq (k : Nat) : greedyRow (k+1)=row k := by
  induction k with
  | zero => rfl
  | succ k ih => change pick (row k)::greedyRow (k+1)=pick (row k)::row k; rw [ih]

private theorem origin (k : Nat) : 0∈row k := by
  induction k with
  | zero => exact List.mem_cons_self
  | succ k ih => exact List.mem_cons_of_mem _ ih

private theorem was (k z : Nat) (hz : z∈greedyRow k) :
    ∃j,j<k ∧ FrontierGreedyGrowth.value j=z := by
  induction k with
  | zero => exact False.elim (List.not_mem_nil hz)
  | succ k ih =>
    rcases List.mem_cons.mp hz with eq|earlier
    · exact ⟨k,by omega,eq.symm⟩
    · obtain ⟨j,lt,eq⟩ := ih earlier
      exact ⟨j,by omega,eq⟩

private theorem least_free (k z : Nat) (above : ∀u∈greedyRow k,u<z)
    (valid : PrefixTransplant.B3 (fun t => t∈z::greedyRow k)) : FrontierGreedyGrowth.value k≤z := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ k =>
    rw [row_eq] at above valid
    exact (FrontierGreedyGrowth.pick_spec (origin k) (FrontierGreedyGrowth.valid k)).2.2
      z (fun hz => Nat.lt_irrefl z (above z hz)) valid

/-- Once the deadline coefficient pays for grafting the first n greedy
sites, the least viable infinite branch agrees with greedy at every one
of these sites. The source may be an arbitrary cubic B₃ sequence. -/
theorem stabilizes (D M E n : Nat) (a : Nat → Nat)
    (up : ∀i j,i<j → a i<a j) (cap : ∀i,a i≤D*(i+1)^3)
    (uniq : PrefixTransplant.B3 (fun z => ∃i,a i=z)) (budget : price D M≤E)
    (bound : ∀i,i<n → FrontierGreedyGrowth.value i≤M)
    (s : Node (fun k => E*k^3)) (empty : s.row=[]) (dep : s.depth=0) :
    ∀i,i<n → seq s i=FrontierGreedyGrowth.value i := by
  have Mle : M≤E := by unfold price offset at budget; omega
  have path (k : Nat) (len : k≤n) : (orbit s k).row=greedyRow k := by
    induction k with
    | zero => exact empty
    | succ k ih =>
      have prev := ih (by omega)
      let y := FrontierGreedyGrowth.value k
      have ymem : y∈greedyRow (k+1) := List.mem_cons_self
      have big (z : Nat) (hz : z∈greedyRow (k+1)) : z≤M := by
        obtain ⟨i,hi,eq⟩ := was (k+1) z hz
        exact eq ▸ bound i (by omega)
      have B : PrefixTransplant.B3 (fun z => z∈greedyRow (k+1)) := by
        rw [row_eq]
        exact FrontierGreedyGrowth.valid k
      have after : ∀z∈greedyRow k,z<y := by
        intro z hz
        obtain ⟨i,hi,eq⟩ := was k z hz
        exact eq ▸ FrontierGreedyGrowth.strict i k hi
      have alive := graft_viable D M E (k+1) a up cap uniq (greedyRow (k+1)) y ymem B big budget
      have enough : y≤E*(k+1)^3 := Nat.le_trans (Nat.le_trans (big y ymem) Mle)
        (Nat.le_mul_of_pos_right E (Nat.pow_pos (by omega)))
      have test : Eligible (fun j => E*j^3) (s.depth+k) (orbit s k).row y := by
        rw [dep,Nat.zero_add,prev]
        exact ⟨after,enough,B⟩
      have remain : Viable (fun j => E*j^3) (s.depth+k+1) (y::(orbit s k).row) := by
        rw [dep,Nat.zero_add,prev]
        exact alive
      have small := least_next s k y test remain
      have spec := (FrontierCanonicalPath.spec (orbit s k)).1
      rw [prev] at spec
      have rev := least_free k (seq s k) spec.1 spec.2.2
      have eq := Nat.le_antisymm small rev
      change seq s k::(orbit s k).row=y::greedyRow k
      rw [eq,prev]
  intro i hi
  have h := path (i+1) (by omega)
  exact (List.cons.inj h).1

end Erdos41.CanonicalGreedyCap
#print axioms Erdos41.CanonicalGreedyCap.graft_viable
#print axioms Erdos41.CanonicalGreedyCap.stabilizes

