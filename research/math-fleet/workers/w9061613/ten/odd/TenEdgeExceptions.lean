import PairedWalks

namespace PentominoTenEdge

def near (i : Fin 3) (x : Nat) :=
  if i.val=0 then (if x=2 then 8 else if x=3 then 1 else if x=6 then 2 else 0)
  else if i.val=1 then (if x=3 then 1 else if x=6 ∨ x=9 then 2 else 0)
  else (if x=0 ∨ x=9 then 2 else if x=6 then 1 else 0)

def corner (i : Fin 3) : Nat := if i.val=0 then 220 else if i.val=1 then 572 else 434
def far (x : Nat) := if x=2 then 8 else if x=3 then 1 else 0

def fronts (bits : Nat→Nat) : Nat→List Nat
  | 0 => [0]
  | k+1 => ((fronts bits k).flatMap (fun w=>PentominoRowScan.successors 10 w (bits k))).eraseDups

def rep (k : Nat) := if k<31 then k else 31+(k-31)%6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem period : ∀ i : Fin 3, (fronts (near i) 37).all (fun s=>(fronts (near i) 31).contains s)=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem absent : ∀ j : Fin 3, (List.range 13).all (fun i=>(fronts (near j) (24+i)).all (fun s=>
    (PentominoOrdinaryFrontier.farCandidates 10 s).all (fun t=>!(fronts far 4).contains t)))=true := by
  decide +kernel

theorem advance {bits : Nat→Nat} {k u v : Nat} (before : u∈fronts bits k)
    (step : v∈PentominoRowScan.successors 10 u (bits k)) : v∈fronts bits (k+1) := by
  simp only [fronts,List.mem_eraseDups,List.mem_flatMap]
  exact ⟨u,before,step⟩

theorem reaches {bits : Nat→Nat} {m : Nat} (L : Nat→Nat) (z : L 0=0)
    (path : ∀ k<m,L (k+1)∈PentominoRowScan.successors 10 (L k) (bits k)) : L m∈fronts bits m := by
  have walk : ∀ k≤m,L k∈fronts bits k := by
    intro k
    induction k with
    | zero => intro _; simp [z,fronts]
    | succ k ih => intro h; exact advance (ih (by omega)) (path k (by omega))
  exact walk m (by omega)

theorem periodic_reach (j : Fin 3) {m : Nat} (L : Nat→Nat) (start : L 0=0)
    (path : ∀ k<m,L (k+1)∈PentominoRowScan.successors 10 (L k) (near j k)) : L m∈fronts (near j) (rep m) := by
  have walk : ∀ k≤m,L k∈fronts (near j) (rep k) := by
    intro k
    induction k with
    | zero => intro _; simp [start,rep,fronts]
    | succ k ih =>
      intro bound
      have eq : near j k=near j (rep k) := by
        by_cases short : k<31
        · simp [rep,short]
        · have bound : 31≤rep k := by simp [rep,short]
          have a : k≠0 ∧ k≠2 ∧ k≠3 ∧ k≠9 ∧ k≠6 := by omega
          have b : rep k≠0 ∧ rep k≠2 ∧ rep k≠3 ∧ rep k≠9 ∧ rep k≠6 := by omega
          simp [near,a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2,b.1,b.2.1,b.2.2.1,b.2.2.2.1,b.2.2.2.2]
      have step := path k (by omega)
      rw [eq] at step
      have next := advance (ih (by omega)) step
      by_cases endPhase : 31≤k ∧ (k-31)%6=5
      · have e : rep k+1=37 := by unfold rep; split <;> omega
        have b : rep (k+1)=31 := by unfold rep; split <;> omega
        rw [e] at next
        rw [b]
        simpa using List.all_eq_true.mp (period j) _ next
      · have e : rep (k+1)=rep k+1 := by unfold rep; split <;> split <;> omega
        simpa only [e] using next
  exact walk m (by omega)

theorem no_walk (j : Fin 3) {m u v : Nat} (late : 24≤m) (A : u∈fronts (near j) (rep m)) (B : v∈fronts far 4)
    (join : v∈PentominoOrdinaryFrontier.farCandidates 10 u) : False := by
  have bounds : 24≤rep m ∧ rep m<37 := by unfold rep; split <;> omega
  have eq : 24+(rep m-24)=rep m := by omega
  have stage := List.all_eq_true.mp (absent j) (rep m-24) (List.mem_range.mpr (by omega))
  rw [eq] at stage
  have result := List.all_eq_true.mp (List.all_eq_true.mp stage _ A) _ join
  have mem : (fronts far 4).contains v=true := by simpa using B
  simp [mem] at result

end PentominoTenEdge
#print axioms PentominoTenEdge.period
#print axioms PentominoTenEdge.absent
#print axioms PentominoTenEdge.no_walk
