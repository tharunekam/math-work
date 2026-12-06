import LowerBandNumeric

set_option maxHeartbeats 150000


/-! The Bellman inequality for a real registered half-strip, in the exact
seventeen-digit two-column word order used by the lower endpoint tables. -/
namespace CapDP.LowerBandChart
open OMA.S_oeis_a214294 Packing33Pilot CapDP.LowerBand

def word (s : LowerTransfer.Seam) : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,r => (seamDigit s r).val :: word s n (r+1)

theorem input_word {F : Family} (h : IsPacking 33 F) (rev : Bool) (j w n r : Nat) (limit : j≤31) :
    (marks h rev j w n r).map Mark.input=word (LowerPhysical.state h rev j) n r := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih => simp only [marks,word,List.map_cons,input_numeric h rev j w r limit,ih]

theorem output_word {F : Family} (h : IsPacking 33 F) (rev : Bool) (j w n r : Nat) (limit : j+w≤31) :
    (marks h rev j w n r).map Mark.output=word (LowerPhysical.state h rev (j+w)) n r := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih => simp only [marks,word,List.map_cons,output_numeric h rev j w r limit,ih]

def readDigits (t : Table) : List Nat → Nat → Nat × Nat
  | [],n => (n,0)
  | d::ds,n =>
    let next := edge t n d
    let rest := readDigits t ds (next/32)
    (rest.1,next%32+rest.2)

def value (t : Table) (ds : List Nat) (root : Nat) : Nat × Nat :=
  let p := readDigits t ds (root/32)
  (p.1,root%32+p.2)

theorem follow_values (t : Table) (as : List Mark) (q : State) :
    let f := follow t as q
    let a := readDigits t (as.map Mark.input) q.source
    let b := readDigits t (as.map Mark.output) q.target
    f.source=a.1 ∧ f.target=b.1 ∧ f.paid=q.paid+a.2+(as.map Mark.holes).sum ∧
      f.claimed=q.claimed+b.2 := by
  induction as generalizing q with
  | nil => simp [follow,readDigits]
  | cons a as ih =>
    obtain ⟨i,o,p,c⟩ := ih (move t q a)
    simp only [follow,List.map_cons,readDigits,List.sum_cons]
    refine ⟨i,o,?_,?_⟩
    · simp only [move] at p
      omega
    · simp only [move] at c
      omega

private theorem checked_word (t : Table) (w cap src dst : Nat) (ss : List Stage) (as : List Mark)
    (pass : Shared.check t w cap ss [initial src dst]=true)
    (history : RowsRun t w ss (initial src dst) (follow t as (initial src dst)))
    (bottom : (follow t as (initial src dst)).low=0) (flush : (follow t as (initial src dst)).high=0)
    (alive : (value t (as.map Mark.input) src).1=1)
    (room : (value t (as.map Mark.input) src).2+(as.map Mark.holes).sum≤cap) :
    (value t (as.map Mark.output) dst).1=1 ∧
    (value t (as.map Mark.output) dst).2≤(value t (as.map Mark.input) src).2+(as.map Mark.holes).sum := by
  have safe := Shared.sound pass (initial src dst) List.mem_cons_self
  obtain ⟨i,o,p,c⟩ := follow_values t as (initial src dst)
  change (follow t as (initial src dst)).source=(value t (as.map Mark.input) src).1 at i
  change (follow t as (initial src dst)).target=(value t (as.map Mark.output) dst).1 at o
  change (follow t as (initial src dst)).paid=
    (value t (as.map Mark.input) src).2+(as.map Mark.holes).sum at p
  change (follow t as (initial src dst)).claimed=(value t (as.map Mark.output) dst).2 at c
  have affordable : (follow t as (initial src dst)).paid≤cap := p.trans_le room
  obtain ⟨yes,ok⟩ := safe _ history (i.trans alive) affordable bottom flush
  exact ⟨o.symm.trans yes,by rwa [←c,←p]⟩

private theorem checked_word_of_eq (t : Table) (w cap src dst : Nat)
    (ss : List Stage) (as : List Mark) (ins outs : List Nat) (cost : Nat)
    (hi : (as.map Mark.input)=ins) (ho : (as.map Mark.output)=outs)
    (hc : (as.map Mark.holes).sum=cost)
    (pass : Shared.check t w cap ss [initial src dst]=true)
    (history : RowsRun t w ss (initial src dst) (follow t as (initial src dst)))
    (bottom : (follow t as (initial src dst)).low=0)
    (flush : (follow t as (initial src dst)).high=0)
    (alive : (value t ins src).1=1) (room : (value t ins src).2+cost≤cap) :
    (value t outs dst).1=1 ∧ (value t outs dst).2≤(value t ins src).2+cost := by
  subst ins
  subst outs
  subst cost
  exact checked_word t w cap src dst ss as pass history bottom flush alive room

set_option maxHeartbeats 1000000 in
theorem registered_bellman {F : Family} (h : IsPacking 33 F) (rev : Bool) (j w : Nat)
    (within : j+w≤LowerPhysical.width rev) (t : Table) (cap src dst : Nat)
    (pass : Shared.check t w cap (stageList F rev j w 17 0) [initial src dst]=true)
    (alive : (value t (word (LowerPhysical.state h rev j) 17 0) src).1=1)
    (room : (value t (word (LowerPhysical.state h rev j) 17 0) src).2+
      LowerPhysical.coreCost F rev w j≤cap) :
    (value t (word (LowerPhysical.state h rev (j+w)) 17 0) dst).1=1 ∧
    (value t (word (LowerPhysical.state h rev (j+w)) 17 0) dst).2≤
      (value t (word (LowerPhysical.state h rev j) 17 0) src).2+LowerPhysical.coreCost F rev w j := by
  have bound : LowerPhysical.width rev≤16 := by cases rev <;> decide
  have limit : j+w≤31 := by omega
  have hi := input_word h rev j w 17 0 (by omega)
  have ho := output_word h rev j w 17 0 limit
  have hc := exact_cost h rev j w within
  obtain ⟨path,bottom,flush⟩ := registered_band h rev j w limit t src dst
  exact checked_word_of_eq t w cap src dst (stageList F rev j w 17 0)
    (marks h rev j w 17 0) (word (LowerPhysical.state h rev j) 17 0)
    (word (LowerPhysical.state h rev (j+w)) 17 0) (LowerPhysical.coreCost F rev w j)
    hi ho hc pass path bottom flush alive room

end CapDP.LowerBandChart
