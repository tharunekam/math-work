import SingleStarPrefix

namespace Erdos132.SingleStarPrefix
open Erdos132.SixRootMasks (names maskAllows)
open Erdos132.ReflectedPattern (digit)

def oldFour (n word : Nat) (pins : List Nat) : List Nat :=
  (List.range 4).flatMap fun i => ((List.range 4).filter fun j => decide (i<j)).map
    fun j => digit n word (pins[i]?.getD 0) (pins[j]?.getD 0)

def chartKey (observed : List Nat) : Nat × Nat :=
  let a := names [] observed
  (base5 (a.take 6),base5 (a.drop 6))

def modelKey (word : Nat) (p : List Nat) : Nat × Nat :=
  chartKey (oldFour 5 word p ++ (List.range 4).map fun i => digit 5 word
    (p[i]?.getD 0) (p[4]?.getD 0))

def restrictionKey (b : Bank) (q : Slice) (localStar : Nat) : Nat × Nat :=
  let w := b.base.foldr (fun c t => c+8*t) 0
  chartKey (oldFour 7 w q.pins ++ (List.range 4).map (atPin localStar))

def registered (lookup : Nat → Nat) (v : Nat × Nat) : Bool := maskAllows (lookup v.1) v.2

def Slice.agrees (b : Bank) (lookup : Nat → Nat) (q : Slice) : Bool :=
  (List.range 625).all fun s =>
    decide (maskAllows q.mask s=registered lookup (restrictionKey b q s))

def agree (b : Bank) (lookup : Nat → Nat) : Bool :=
  (List.range 8).all fun d => (b.levels[d]?.getD []).all (Slice.agrees b lookup)

def modelValid (lookup : Nat → Nat) (orders : List (List Nat)) (w : Nat) : Bool :=
  orders.all fun p => registered lookup (modelKey w p)

theorem allowed_of_model {b : Bank} {lookup : Nat → Nat} {q : Slice} (ok : q.agrees b lookup=true)
    {localStar : Nat} (bound : localStar<625) {w : Nat} {orders : List (List Nat)}
    (known : modelValid lookup orders w=true) {p : List Nat} (hp : p∈orders)
    (same : restrictionKey b q localStar=modelKey w p) : maskAllows q.mask localStar=true := by
  have matches := of_decide_eq_true (List.all_eq_true.mp ok localStar (List.mem_range.mpr bound))
  have accepted := List.all_eq_true.mp known p hp
  rw [matches,same]
  exact accepted

private theorem base5_bound (xs : List Nat) (small : ∀ a∈xs,a<5) : base5 xs<5^xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have hd := small x (by simp)
    have tl := ih (fun a ha => small a (List.mem_cons_of_mem _ ha))
    simp only [base5,List.length_cons,Nat.pow_succ]
    omega

/-- The only numerical assumptions used while following a physical star are its
partial incident-frequency caps and representation of the tested five-site words. -/
theorem pass_of_five (b : Bank) (layout : wellFormed b=true) (lookup : Nat → Nat)
    (agreeing : agree b lookup=true) (models : List Nat) (orders : List (List Nat))
    (modelOK : models.all (modelValid lookup orders)=true) (labels : Nat → Nat)
    (cap : ∀ j<7,let c := labels (b.order[j]?.getD 0)
      b.base.count c+((b.order.take (j+1)).map (atPin (path b labels (j+1)))).count c≤13)
    (represented : ∀ j<7,∀ q∈b.levels[j+1]?.getD [],∃ w∈models,∃ p∈orders,
      restrictionKey b q (base5 (q.pins.map (atPin (path b labels (j+1)))))=modelKey w p) :
    ∀ j<7,pass b (j+1) (path b labels (j+1)) (labels (b.order[j]?.getD 0))=true := by
  intro j hj
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true (cap j hj),?_⟩
  apply List.all_eq_true.mpr
  intro q hq
  have depth : j+1∈List.range 8 := List.mem_range.mpr (by omega)
  have checkedCuts := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp layout).2).2
  have good := List.all_eq_true.mp (List.all_eq_true.mp checkedCuts (j+1) depth) q hq
  have arity := (of_decide_eq_true (Bool.and_eq_true_iff.mp good).1).1
  have below := base5_bound (q.pins.map (atPin (path b labels (j+1)))) (by
    intro v hv
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hv
    exact Nat.mod_lt _ (by decide : 0<5))
  rw [List.length_map,arity] at below
  obtain ⟨w,hw,p,hp,agreed⟩ := represented j hj q hq
  exact allowed_of_model (List.all_eq_true.mp (List.all_eq_true.mp agreeing (j+1) depth) q hq)
    below (List.all_eq_true.mp modelOK w hw) hp agreed

theorem key_of_observations {α : Type} [DecidableEq α] (a b : List Nat) (x y : Nat → α)
    (ix : Function.Injective x) (iy : Function.Injective y) (observed : a.map x=b.map y) :
    chartKey a=chartKey b := by
  have left : names [] (a.map x)=names [] a := Erdos132.SixRootMasks.names_map ix [] a
  have right : names [] (b.map y)=names [] b := Erdos132.SixRootMasks.names_map iy [] b
  have equality := congrArg (names ([] : List α)) observed
  rw [left,right] at equality
  simp only [chartKey,equality]

end Erdos132.SingleStarPrefix
#print axioms Erdos132.SingleStarPrefix.allowed_of_model
#print axioms Erdos132.SingleStarPrefix.pass_of_five
#print axioms Erdos132.SingleStarPrefix.key_of_observations
