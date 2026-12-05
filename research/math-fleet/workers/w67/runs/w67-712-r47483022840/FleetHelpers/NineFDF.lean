import FleetHelpers.TripartiteOrientation
import FleetHelpers.NineColourRigid

namespace FleetHelpers.NineFDF
open FleetHelpers.TournamentPattern
open FleetHelpers.BlockOrientation (entry mass)
abbrev V := Fin 9
abbrev Model := Fin 4

/-- The canonical outgoing row masks from the exhaustive nine-colour
uniform census, ordered from most significant column to least. -/
def rows : Nat → List Nat
  | 0 => [7,7,7,448,448,448,56,56,56]
  | 1 => [7,7,11,448,448,388,112,56,56]
  | 2 => [7,11,25,448,388,262,224,112,56]
  | 3 => [7,25,25,448,262,262,224,224,56]
  | _ => []

def tag (i : V) : Fin 3 := ⟨i.val/3,by omega⟩
def row (m : Model) (i : V) := (rows m.val)[i.val]?.getD 0
def arc (m : Model) (i j : V) : Bool := (row m i).testBit (8-j.val)
def goodAt (m : Model) (i j k : V) : Bool :=
  !(arc m i j && arc m i k) && (arc m i j || arc m j i || arc m i k || arc m k i)
def edge (m : Model) (i j k : V) : Bool := goodAt m i j k && goodAt m j k i && goodAt m k i j

def orderTable : Nat → Nat → List V
  | 0, 0 => [3,4,5,6,7,8]
  | 0, 1 => [6,7,8,0,1,2]
  | 0, 2 => [0,1,2,3,4,5]
  | 1, 0 => [3,4,6,5,7,8]
  | 1, 1 => [7,8,2,6,0,1]
  | 1, 2 => [0,1,5,2,3,4]
  | 2, 0 => [3,6,4,7,5,8]
  | 2, 1 => [8,2,7,1,6,0]
  | 2, 2 => [0,5,1,4,2,3]
  | 3, 0 => [3,6,7,4,5,8]
  | 3, 1 => [8,1,2,6,7,0]
  | 3, 2 => [0,4,5,1,2,3]
  | _, _ => []

def rel (m : Model) (i j : V) := arc m i j=true

def pairShape (m : Model) (i j : V) : Prop :=
  (rel m i j → ¬rel m j i) ∧ (tag i=tag j → ¬rel m i j) ∧
    (tag i≠tag j → rel m i j ∨ rel m j i)
instance (m : Model) (i j : V) : Decidable (pairShape m i j) := by unfold pairShape rel; infer_instance

def accepted (m : Model) (i j k : V) : Prop :=
  ¬(tag j=tag i ∧ tag k=tag i) ∧ ¬(rel m i j ∧ rel m i k) ∧
    ¬(rel m j k ∧ rel m j i) ∧ ¬(rel m k i ∧ rel m k j)
instance (m : Model) (i j k : V) : Decidable (accepted m i j k) := by unfold accepted rel; infer_instance

def reverseCheck (m : Model) : List V → Bool
  | [] => true
  | i::l => l.all (fun j=> !arc m i j) && reverseCheck m l

def ordShape (m : Model) (b : Fin 3) : Bool :=
  let l:=orderTable m.val b.val
  decide l.Nodup && reverseCheck m l &&
    (List.finRange 9).all (fun i=>decide (i∈l ↔ tag i≠b))

private theorem every {n : Nat} {f : Fin n → Bool} (h : (List.finRange n).all f=true) (i : Fin n) :
    f i=true := List.all_eq_true.mp h i (List.mem_finRange i)

set_option maxRecDepth 16000
set_option maxHeartbeats 0
private theorem pairs_checked :
    (List.finRange 4).all (fun m=>(List.finRange 9).all (fun i=>(List.finRange 9).all
      (fun j=>decide (pairShape m i j))))=true := by decide +kernel

private theorem faces_checked :
    (List.finRange 4).all (fun m=>(List.finRange 9).all (fun i=>(List.finRange 9).all
      (fun j=>(List.finRange 9).all (fun k=>edge m i j k == decide (accepted m i j k)))))=true := by
  decide +kernel

private theorem orders_checked :
    (List.finRange 4).all (fun m=>(List.finRange 3).all (fun b=>ordShape m b))=true := by decide +kernel

theorem pair (m : Model) (i j : V) : pairShape m i j :=
  of_decide_eq_true (every (every (every pairs_checked m) i) j)

theorem tensor (m : Model) :
    (fun i j k=>flag (edge m i j k=true)) = entry tag (rel m) := by
  funext i j k
  have h := every (every (every (every faces_checked m) i) j) k
  have equal : edge m i j k=decide (accepted m i j k) := beq_iff_eq.mp h
  rw [equal]
  change flag (decide (accepted m i j k)=true)=flag (accepted m i j k)
  rw [decide_eq_true_eq]

theorem reverse_sound (m : Model) (l : List V) (h : reverseCheck m l=true) :
    SinkOrder.Reverse (rel m) l := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨?_,ih tail⟩
    intro j hj
    have negative := List.all_eq_true.mp head j hj
    simpa [rel] using negative

theorem orders (m : Model) (b : Fin 3) : TripartiteOrientation.OrderedOutside tag (rel m) b := by
  have h := every (every orders_checked m) b
  obtain ⟨first,membership⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨uniq,reverse⟩ := Bool.and_eq_true_iff.mp first
  exact ⟨orderTable m.val b.val,of_decide_eq_true uniq,reverse_sound m _ reverse,
    fun i=>of_decide_eq_true (every membership i)⟩

theorem upper (m : Model) (x : V → ℝ) (xn : ∀ i,0≤x i) (hx : ∑ i,x i=1) :
    score (fun i j k=>flag (edge m i j k=true)) x≤5/9 := by
  rw [tensor]
  exact TripartiteOrientation.upper tag (rel m) (fun {i j}=>(pair m i j).1)
    (fun {i j}=>(pair m i j).2.1) (fun {i j}=>(pair m i j).2.2) (orders m) x xn hx

theorem equality (m : Model) (x : V → ℝ) (xn : ∀ i,0≤x i) (hx : ∑ i,x i=1)
    (sat : score (fun i j k=>flag (edge m i j k=true)) x=5/9) :
    (∀ b,mass tag x b=1/3) ∧ (∀ i,0<x i → outMass (rel m) x i=1/3) := by
  rw [tensor] at sat
  exact TripartiteOrientation.equality tag (rel m) (fun {i j}=>(pair m i j).1)
    (fun {i j}=>(pair m i j).2.1) (fun {i j}=>(pair m i j).2.2) (orders m) x xn hx sat

/-- Exact alias for the twin-free representative already used in the
nine-colour certificate family's original ordered-position interface. -/
theorem original_third (i j k : V) :
    edge 2 i j k = NineColourRigid.edge i.val j.val k.val := by
  have rows_eq (a : V) : row 2 a=NineColourRigid.row a.val := by fin_cases a <;> rfl
  simp only [edge,goodAt,arc,NineColourRigid.edge,NineColourRigid.goodAt,NineColourRigid.arc,rows_eq]

#print axioms upper
#print axioms equality
#print axioms original_third
end FleetHelpers.NineFDF
