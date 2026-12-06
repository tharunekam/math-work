prelude
import Init.Data.List.Perm
import Init.Data.List.Range
import Init.Data.Nat.MinMax
import Init.Data.List.Nat.Pairwise
import Init.Data.List.Find
import Init.Data.List.Nat.Range
import Init.Omega
import Init.RCases
import Init.ByCases
import Init.TacticsExtra
open Classical
class RecoveryCost (A : Type) extends Add A, Neg A, LE A, OfNat A 0 where
  add_assoc (x y z : A) : (x+y)+z=x+(y+z)
  add_comm (x y : A) : x+y=y+x
  add_zero (x : A) : x+0=x
attribute [simp] RecoveryCost.add_zero
section
variable {A : Type} [RecoveryCost A]
local notation "ℝ" => A
local notation "ℕ" => Nat
open RecoveryCost
namespace OMA.S_mo_515627
def undirected (w : ℕ → ℕ → ℝ) (i j : ℕ) := w (min i j) (max i j)

def pathCost (w : ℕ → ℕ → ℝ) : List ℕ → ℝ
  | [] => 0
  | [_] => 0
  | x :: y :: xs => w x y + pathCost w (y :: xs)

def admissiblePath (n : ℕ) (w : ℕ → ℕ → ℝ) (t : List ℕ) :=
  t.Perm (List.range n) ∧ ∀ s, s.Perm (List.range n) → pathCost w t ≤ pathCost w s


def walkCost {V : Type} (w : V → V → ℝ) (x : V) : List V → V → ℝ
  | [], y => w x y
  | z :: zs, y => w x z + walkCost w z zs y

def tourCost (w : ℕ → ℕ → ℝ) : List ℕ → ℝ
  | [] => 0
  | x :: xs => walkCost w x xs x

def admissibleTour (n : ℕ) (w : ℕ → ℕ → ℝ) (t : List ℕ) :=
  t.Perm (List.range n) ∧ ∀ s, s.Perm (List.range n) → tourCost w t ≤ tourCost w s

end OMA.S_mo_515627

namespace OMA.TspRecovery
open OMA.S_mo_515627

theorem pathCost_map (w : Nat → Nat → ℝ) (f : Nat → Nat) (t : List Nat) :
    pathCost w (t.map f) = pathCost (fun i j => w (f i) (f j)) t := by
  match t with
  | [] => rfl
  | [_] => rfl
  | x :: y :: ys =>
    change w (f x) (f y) + pathCost w ((y::ys).map f) =
      w (f x) (f y) + pathCost (fun i j => w (f i) (f j)) (y::ys)
    rw [pathCost_map w f (y::ys)]

theorem pathCost_congr_on (w w' : Nat → Nat → ℝ) (t : List Nat)
    (agree : ∀ i ∈ t, ∀ j ∈ t, w i j = w' i j) : pathCost w t = pathCost w' t := by
  match t with
  | [] => rfl
  | [_] => rfl
  | x :: y :: ys =>
    change w x y + pathCost w (y::ys) = w' x y + pathCost w' (y::ys)
    rw [agree x (by simp) y (by simp), pathCost_congr_on w w' (y::ys)
      (fun i hi j hj => agree i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj))]

theorem pathCost_congr_range {k : Nat} (w w' : Nat → Nat → ℝ) {t : List Nat}
    (order : t.Perm (List.range k)) (agree : ∀ i j, i < k → j < k → w i j = w' i j) :
    pathCost w t = pathCost w' t :=
  pathCost_congr_on w w' t (fun i hi j hj =>
    agree i j (List.mem_range.mp (order.mem_iff.mp hi)) (List.mem_range.mp (order.mem_iff.mp hj)))

theorem admissiblePath_congr {k : Nat} (w w' : Nat → Nat → ℝ) (t : List Nat)
    (agree : ∀ i j, i < k → j < k → w i j = w' i j) :
    admissiblePath k w t ↔ admissiblePath k w' t := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro s hs
    rw [← pathCost_congr_range w w' h.1 agree,← pathCost_congr_range w w' hs agree]
    exact h.2 s hs
  · intro h
    refine ⟨h.1,?_⟩
    intro s hs
    rw [pathCost_congr_range w w' h.1 agree,pathCost_congr_range w w' hs agree]
    exact h.2 s hs

omit [RecoveryCost A] in
theorem undirected_agree_on_range {k : Nat} (w w' : Nat → Nat → ℝ)
    (agree : ∀ i j, i < k → j < k → w i j = w' i j) (i j : Nat) (hi : i < k) (hj : j < k) :
    undirected w i j = undirected w' i j :=
  agree _ _ (Nat.lt_of_le_of_lt (Nat.min_le_left i j) hi) (Nat.max_lt.mpr ⟨hi,hj⟩)

theorem relabel_optimal {k : Nat} (U : List Nat) (len : U.length = k)
    (nodup : U.Nodup) (w : Nat → Nat → ℝ) (symm : ∀ i j, w i j = w j i)
    (t : List Nat) (h : admissiblePath k
      (undirected (fun i j => w (U[i]?.getD 0) (U[j]?.getD 0))) t) :
    (t.map (fun i => U[i]?.getD 0)).Perm U ∧
      ∀ s, s.Perm U → pathCost w (t.map (fun i => U[i]?.getD 0)) ≤ pathCost w s := by
  let f := fun i : Nat => U[i]?.getD 0
  let g := fun v : Nat => U.idxOf v
  have rangeMap : (List.range k).map f = U := by
    apply List.ext_getElem (by simp [len])
    intro i hi hu
    simp only [List.getElem_map,List.getElem_range,f,List.getElem?_eq_getElem hu,Option.getD_some]
  have rightInv (i : Nat) (hi : i ∈ List.range k) : g (f i) = i := by
    have hl : i < U.length := len ▸ List.mem_range.mp hi
    simpa only [f,g,List.getElem?_eq_getElem hl,Option.getD_some] using nodup.idxOf_getElem i hl
  have leftInv (v : Nat) (hv : v ∈ U) : f (g v) = v := by
    have hl := List.idxOf_lt_length_of_mem hv
    simpa only [f,g,List.getElem?_eq_getElem hl,Option.getD_some] using List.getElem_idxOf hl
  have labels : U.map g = List.range k := by
    calc
      U.map g = ((List.range k).map f).map g := congrArg (List.map g) rangeMap.symm
      _ = (List.range k).map id := by
        rw [List.map_map]
        exact List.map_congr_left rightInv
      _ = _ := List.map_id _
  have weights : undirected (fun i j => w (f i) (f j)) = fun i j => w (f i) (f j) := by
    funext i j
    rcases Nat.le_total i j with hle | hle
    · simp only [undirected,Nat.min_eq_left hle,Nat.max_eq_right hle]
    · simpa only [undirected,Nat.min_eq_right hle,Nat.max_eq_left hle] using symm (f j) (f i)
  refine ⟨?_,?_⟩
  · change (t.map f).Perm U
    rw [← rangeMap]
    exact h.1.map f
  · intro s hs
    have back : (s.map g).map f = s := by
      calc
        _ = s.map id := by
          rw [List.map_map]
          exact List.map_congr_left (fun v hv => leftInv v (hs.mem_iff.mp hv))
        _ = _ := List.map_id _
    have order : (s.map g).Perm (List.range k) := labels ▸ hs.map g
    have le := h.2 (s.map g) order
    change pathCost (undirected (fun i j => w (f i) (f j))) t ≤
      pathCost (undirected (fun i j => w (f i) (f j))) (s.map g) at le
    rw [weights,← pathCost_map w f t,← pathCost_map w f (s.map g),back] at le
    exact le

def inputWeight (n : Nat) (w : Nat → Nat → ℝ) (i j : Nat) : ℝ :=
  if i<n ∧ j<n then w i j else 0

def effectiveWeight (n : Nat) (w : Nat → Nat → ℝ) : Nat → Nat → ℝ :=
  undirected (inputWeight n w)

theorem walkCost_congr_range {k : Nat} (w w' : Nat → Nat → ℝ)
    (agree : ∀ i j, i < k → j < k → w i j = w' i j)
    (start finish : Nat) (mid : List Nat) (hs : start < k) (hf : finish < k)
    (hm : ∀ x ∈ mid, x < k) : walkCost w start mid finish = walkCost w' start mid finish := by
  induction mid generalizing start with
  | nil => exact agree start finish hs hf
  | cons x xs ih =>
    have hx : x < k := hm x (by simp)
    change w start x + walkCost w x xs finish = w' start x + walkCost w' x xs finish
    rw [agree start x hs hx, ih x hx (fun y hy => hm y (List.mem_cons_of_mem _ hy))]

theorem tourCost_congr_range {k : Nat} (w w' : Nat → Nat → ℝ) {t : List Nat}
    (order : t.Perm (List.range k)) (agree : ∀ i j, i < k → j < k → w i j = w' i j) :
    tourCost w t = tourCost w' t := by
  cases t with
  | nil => rfl
  | cons x xs =>
    have bounds : ∀ y ∈ x::xs, y < k := fun y hy => List.mem_range.mp (order.mem_iff.mp hy)
    have hx := bounds x (by simp)
    exact walkCost_congr_range w w' agree x x xs hx hx
      (fun y hy => bounds y (List.mem_cons_of_mem _ hy))

theorem admissibleTour_congr {k : Nat} (w w' : Nat → Nat → ℝ) (t : List Nat)
    (agree : ∀ i j, i < k → j < k → w i j = w' i j) :
    admissibleTour k w t ↔ admissibleTour k w' t := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro s hs
    rw [← tourCost_congr_range w w' h.1 agree, ← tourCost_congr_range w w' hs agree]
    exact h.2 s hs
  · intro h
    refine ⟨h.1,?_⟩
    intro s hs
    rw [tourCost_congr_range w w' h.1 agree, tourCost_congr_range w w' hs agree]
    exact h.2 s hs

theorem effectiveWeight_agree (n : Nat) (w : Nat → Nat → ℝ) (i j : Nat) (hi : i<n) (hj : j<n) :
    effectiveWeight n w i j = undirected w i j :=
  undirected_agree_on_range (inputWeight n w) w
    (fun _ _ ha hb => if_pos ⟨ha,hb⟩) i j hi hj

theorem effectivePath_iff (n : Nat) (w : Nat → Nat → ℝ) (t : List Nat) :
    admissiblePath n (effectiveWeight n w) t ↔ admissiblePath n (undirected w) t :=
  admissiblePath_congr _ _ t (effectiveWeight_agree n w)

theorem effectiveTour_iff (n : Nat) (w : Nat → Nat → ℝ) (t : List Nat) :
    admissibleTour n (effectiveWeight n w) t ↔ admissibleTour n (undirected w) t :=
  admissibleTour_congr _ _ t (effectiveWeight_agree n w)

end OMA.TspRecovery

end
#print axioms OMA.TspRecovery.walkCost_congr_range
#print axioms OMA.TspRecovery.tourCost_congr_range
#print axioms OMA.TspRecovery.admissibleTour_congr
#print axioms OMA.TspRecovery.effectiveWeight_agree
#print axioms OMA.TspRecovery.effectivePath_iff
#print axioms OMA.TspRecovery.effectiveTour_iff
