import PairedWalks

namespace PentominoFourEdge

def near (x : Nat) := if x=0 ∨ x=9 then 2 else if x=6 then 1 else 0
def far (x : Nat) := if x=2 then 8 else if x=3 then 1 else 0

def fronts (bits : Nat→Nat) : Nat→List Nat
  | 0 => [0]
  | k+1 => ((fronts bits k).flatMap (fun w=>PentominoRowScan.successors 7 w (bits k))).eraseDups

def rep (k : Nat) := if k<24 then k else 24+(k-24)%6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem period : (fronts near 30).all (fun s=>(fronts near 24).contains s)=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem absent : (List.range 6).all (fun i=>(fronts near (24+i)).all (fun s=>
    (PentominoOrdinaryFrontier.farCandidates 7 s).all (fun t=>!(fronts far 4).contains t)))=true := by
  decide +kernel

theorem advance {bits : Nat→Nat} {k u v : Nat} (before : u∈fronts bits k)
    (step : v∈PentominoRowScan.successors 7 u (bits k)) : v∈fronts bits (k+1) := by
  simp only [fronts,List.mem_eraseDups,List.mem_flatMap]
  exact ⟨u,before,step⟩

theorem reaches {bits : Nat→Nat} {m : Nat} (L : Nat→Nat) (z : L 0=0)
    (path : ∀ k<m,L (k+1)∈PentominoRowScan.successors 7 (L k) (bits k)) : L m∈fronts bits m := by
  have walk : ∀ k≤m,L k∈fronts bits k := by
    intro k
    induction k with
    | zero => intro _; simp [z,fronts]
    | succ k ih => intro h; exact advance (ih (by omega)) (path k (by omega))
  exact walk m (by omega)

theorem periodic_reach {m : Nat} (L : Nat→Nat) (start : L 0=0)
    (path : ∀ k<m,L (k+1)∈PentominoRowScan.successors 7 (L k) (near k)) : L m∈fronts near (rep m) := by
  have walk : ∀ k≤m,L k∈fronts near (rep k) := by
    intro k
    induction k with
    | zero => intro _; simp [start,rep,fronts]
    | succ k ih =>
      intro bound
      have eq : near k=near (rep k) := by
        by_cases short : k<24
        · simp [rep,short]
        · have a : k≠0 ∧ k≠9 ∧ k≠6 := by omega
          have b : 24+(k-24)%6≠0 ∧ 24+(k-24)%6≠9 ∧ 24+(k-24)%6≠6 := by omega
          simp [near,rep,short,a,b]
      have step := path k (by omega)
      rw [eq] at step
      have next := advance (ih (by omega)) step
      by_cases endPhase : 24≤k ∧ (k-24)%6=5
      · have e : rep k+1=30 := by unfold rep; split <;> omega
        have b : rep (k+1)=24 := by unfold rep; split <;> omega
        rw [e] at next
        rw [b]
        simpa using List.all_eq_true.mp period _ next
      · have e : rep (k+1)=rep k+1 := by unfold rep; split <;> split <;> omega
        simpa only [e] using next
  exact walk m (by omega)

theorem no_walk {m u v : Nat} (late : 24≤m) (A : u∈fronts near (rep m)) (B : v∈fronts far 4)
    (join : v∈PentominoOrdinaryFrontier.farCandidates 7 u) : False := by
  have eq : rep m=24+(m-24)%6 := by simp [rep,show ¬m<24 by omega]
  rw [eq] at A
  have stage := List.all_eq_true.mp absent ((m-24)%6) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have result := List.all_eq_true.mp (List.all_eq_true.mp stage _ A) _ join
  have mem : (fronts far 4).contains v=true := by simpa using B
  simp [mem] at result

end PentominoFourEdge
#print axioms PentominoFourEdge.period
#print axioms PentominoFourEdge.absent
#print axioms PentominoFourEdge.no_walk
