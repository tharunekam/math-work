import PairedWalks
namespace PentominoSingleEdge

def pairMask (k : Nat) := if k=0 ∨ k=2 then 1 else 0

def step (k u : Nat) : List Nat :=
  let ordinary := (PentominoRowScan.successors 5 (u/2) (pairMask k)).map (fun q=>2*q+u%2)
  if 15≤k ∧ u%2=0 then ordinary ++ (List.range 5).flatMap (fun y=>
    (PentominoRowScan.successors 5 (u/2) (2^y)).map (fun q=>2*q+1)) else ordinary

def fronts : Nat→List Nat
  | 0 => [0]
  | k+1 => ((fronts k).flatMap (step k)).eraseDups

def fixed : Nat→List Nat
  | 0 => [0]
  | k+1 => ((fixed k).flatMap (fun q=>PentominoRowScan.successors 5 q (pairMask k))).eraseDups

def rep (k : Nat) := if k<28 then k else 28+(k-28)%6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cycle : (fronts 34).all (fun q=>(fronts 28).contains q)=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded : (fronts 28).all (fun q=>(PentominoOrdinaryFrontier.farCandidates 5 (q/2)).all
    (fun u=>!(fixed 4).contains u))=true := by decide +kernel

theorem usual {k u v tag : Nat} (b : tag<2)
    (walk : v∈PentominoRowScan.successors 5 u (pairMask k)) : 2*v+tag∈step k (2*u+tag) := by
  have div : (2*u+tag)/2=u := by omega
  have md : (2*u+tag)%2=tag := by omega
  have member : 2*v+tag∈(PentominoRowScan.successors 5 u (pairMask k)).map (fun q=>2*q+tag) :=
    List.mem_map.mpr ⟨v,walk,rfl⟩
  unfold step
  simp only [div,md]
  split
  · exact List.mem_append_left _ member
  · exact member

theorem spend {k u v y : Nat} (late : 15≤k) (yb : y<5)
    (walk : v∈PentominoRowScan.successors 5 u (2^y)) : 2*v+1∈step k (2*u) := by
  have div : 2*u/2=u := by omega
  have md : 2*u%2=0 := by omega
  unfold step
  simp only [div,md,late,eq_self,and_self,if_true,List.mem_append,List.mem_flatMap,List.mem_map]
  exact Or.inr ⟨y,List.mem_range.mpr yb,v,walk,rfl⟩

theorem periodic {m : Nat} (L : Nat→Nat) (start : L 0=0) (walk : ∀ k<m,L (k+1)∈step k (L k)) :
    L m∈fronts (rep m) := by
  have p : ∀ k≤m,L k∈fronts (rep k) := by
    intro k
    induction k with
    | zero => intro _; simp [rep,fronts,start]
    | succ k ih =>
      intro bound
      have same : step k=step (rep k) := by
        by_cases small : k<28
        · simp [rep,small]
        · have big : 15≤k ∧ 15≤rep k := by unfold rep; split <;> omega
          have z : k≠0 ∧ k≠2 ∧ rep k≠0 ∧ rep k≠2 := by omega
          funext u
          simp [step,pairMask,big.1,big.2,z.1,z.2.1,z.2.2.1,z.2.2.2]
      have st := walk k (by omega)
      rw [same] at st
      have h : L (k+1)∈fronts (rep k+1) := by
        simp only [fronts,List.mem_eraseDups,List.mem_flatMap]
        exact ⟨L k,ih (by omega),st⟩
      by_cases endPhase : 28≤k ∧ (k-28)%6=5
      · have e : rep k+1=34 := by unfold rep; split <;> omega
        have b : rep (k+1)=28 := by unfold rep; split <;> omega
        rw [e] at h
        rw [b]
        simpa using List.all_eq_true.mp cycle _ h
      · have e : rep (k+1)=rep k+1 := by unfold rep; split <;> split <;> omega
        simpa only [e] using h
  exact p m (by omega)

theorem reaches {m : Nat} (L : Nat→Nat) (start : L 0=0)
    (walk : ∀ k<m,L (k+1)∈PentominoRowScan.successors 5 (L k) (pairMask k)) : L m∈fixed m := by
  have p : ∀ k≤m,L k∈fixed k := by
    intro k
    induction k with
    | zero => intro _; simp [fixed,start]
    | succ k ih =>
      intro bound
      simp only [fixed,List.mem_eraseDups,List.mem_flatMap]
      exact ⟨L k,ih (by omega),walk k (by omega)⟩
  exact p m (by omega)

theorem no_single {n x y : Nat} (large : 30≤n) (phase : n%6=4) (late : 15≤x)
    (L R : Nat→Nat) (z : L 0=0) (w : R 0=0)
    (path : ∀ k<n-6,L (k+1)∈PentominoRowScan.successors 5 (L k)
      (if k=x ∧ y<5 then 2^y else pairMask k))
    (back : ∀ k<4,R (k+1)∈PentominoRowScan.successors 5 (R k) (pairMask k))
    (join : R 4∈PentominoOrdinaryFrontier.farCandidates 5 (L (n-6))) : False := by
  let tag := fun k : Nat=>if x<k ∧ y<5 then 1 else 0
  have small (k : Nat) : tag k<2 := by unfold tag; split <;> decide
  have hz : 2*L 0+tag 0=0 := by simp [z,tag]
  have tagged := periodic (m:=n-6) (fun k=>2*L k+tag k) hz (by
    intro k hk
    have move := path k hk
    by_cases special : k=x ∧ y<5
    · have pre : tag k=0 := by simp [tag,special.1]
      have post : tag (k+1)=1 := by simp [tag,special.1,special.2]
      simp only [if_pos special] at move
      simpa only [pre,post,Nat.add_zero] using spend (by omega) special.2 move
    · have tags : tag (k+1)=tag k := by unfold tag; split <;> split <;> omega
      simp only [if_neg special] at move
      simpa only [tags] using usual (small k) move)
  have e : rep (n-6)=28 := by unfold rep; split <;> omega
  rw [e] at tagged
  have div : (2*L (n-6)+tag (n-6))/2=L (n-6) := by have := small (n-6); omega
  have cert := List.all_eq_true.mp excluded _ tagged
  rw [div] at cert
  have no := List.all_eq_true.mp cert _ join
  have yes : (fixed 4).contains (R 4)=true := by simpa using reaches R w back
  simp [yes] at no

end PentominoSingleEdge
#print axioms PentominoSingleEdge.cycle
#print axioms PentominoSingleEdge.excluded
#print axioms PentominoSingleEdge.no_single
