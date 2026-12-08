import ShallowData
namespace PentominoShallowDiagonal

def bits (i x : Nat) : Nat :=
  if x<15 then (((profiles[i]?).getD #[])[x]?).getD 0 else 0

def double (q : Nat) := (doubleId[q]?).getD 0
def flag (i r : Nat) := (((flags[i]?).getD #[])[r]?).getD 0
def right (q : Nat) := (rightFronts[q]?).getD []

def fronts (i : Nat) : Nat → List Nat
  | 0 => [0]
  | x+1 => ((fronts i x).flatMap (fun s => PentominoRowScan.successors 5 s (bits i x))).eraseDups

def rep (k : Nat) := if k<26 then k else 26+(k-26)%6

def period (i : Nat) := (fronts i 32).all (fun s=>(fronts i 26).contains s)

def soundFlags (i : Nat) :=
  (List.range 6).all fun r => (fronts i (26+(r+1)%6)).all fun near =>
    (PentominoOrdinaryFrontier.farCandidates 5 near).all fun far =>
      (List.range 4).all fun q => !(right q).contains far || (flag i r).testBit q

def row (i : Nat) := period i && soundFlags i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem right_checked : (List.range 4).all
    (fun q=>(fronts (double q) 13).all (fun a=>(right q).contains a))=true := by decide +kernel

theorem right_member {q s : Nat} (hq : q<4) (h : s∈fronts (double q) 13) : s∈right q := by
  have qr := List.all_eq_true.mp right_checked q (List.mem_range.mpr hq)
  simpa using List.all_eq_true.mp qr s h

theorem in_next {i x s t : Nat} (before : s∈fronts i x)
    (step : t∈PentominoRowScan.successors 5 s (bits i x)) : t∈fronts i (x+1) := by
  simp only [fronts,List.mem_eraseDups,List.mem_flatMap]
  exact ⟨s,before,step⟩

theorem phase_member {i limit : Nat} (checked : period i=true) (f : Nat→Nat) (origin : f 0=0)
    (path : ∀ k<limit, f (k+1)∈PentominoRowScan.successors 5 (f k) (bits i k)) :
    f limit∈fronts i (rep limit) := by
  have walk : ∀ k≤limit, f k∈fronts i (rep k) := by
    intro k
    induction k with
    | zero => intro _; simp [rep,fronts,origin]
    | succ k ih =>
      intro hb
      have bitsEq : bits i k=bits i (rep k) := by
        by_cases small : k<26
        · simp [rep,small]
        · have late : ¬k<15 := by omega
          have after : ¬26+(k-26)%6<15 := by omega
          simp [bits,rep,small,late,after]
      have move := path k (by omega)
      rw [bitsEq] at move
      have next := in_next (ih (by omega)) move
      by_cases endPhase : 26≤k ∧ (k-26)%6=5
      · have e : rep k+1=32 := by unfold rep; split <;> omega
        have b : rep (k+1)=26 := by unfold rep; split <;> omega
        rw [e] at next
        rw [b]
        simpa using List.all_eq_true.mp checked _ next
      · have e : rep (k+1)=rep k+1 := by unfold rep; split <;> split <;> omega
        simpa only [e] using next
  exact walk limit (Nat.le_refl _)

theorem edge_flag {i q n near far : Nat} (large : 50≤n) (kind : q<4)
    (checked : soundFlags i=true) (left : near∈fronts i (rep (n-15)))
    (opp : far∈fronts (double q) 13) (joined : far∈PentominoOrdinaryFrontier.farCandidates 5 near) :
    (flag i (n%6)).testBit q=true := by
  have normalized : rep (n-15)=26+(n%6+1)%6 := by unfold rep; split <;> omega
  rw [normalized] at left
  have hr := List.all_eq_true.mp checked (n%6) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have hl := List.all_eq_true.mp hr near left
  have hf := List.all_eq_true.mp hl far joined
  have hq := List.all_eq_true.mp hf q (List.mem_range.mpr kind)
  have hit : (right q).contains far=true := by simpa using right_member kind opp
  simpa [hit] using hq

end PentominoShallowDiagonal
#print axioms PentominoShallowDiagonal.phase_member
#print axioms PentominoShallowDiagonal.edge_flag
