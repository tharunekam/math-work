prelude
import Init.Omega
import Init.BinderPredicates
import Init.RCases
import Init.Data.Nat.Lemmas
import Init.Data.List.Lemmas

namespace Erdos39.DenseWindowMoments

/-- Sum an integer-valued weight over a list, retaining multiplicities. -/
def total {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  (xs.map f).sum

private theorem cons_total {α : Type} (x : α) (xs : List α) (f : α → Nat) :
    total (x::xs) f=f x+total xs f := rfl

private theorem zero_total {α : Type} (xs : List α) : total xs (fun _ => 0)=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [cons_total,ih,Nat.zero_add]

private theorem add_total {α : Type} (l : List α) (f g : α → Nat) :
    total l (fun x => f x+g x)=total l f+total l g := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [cons_total,ih]; omega

private theorem mul_total {α : Type} (l : List α) (a : Nat) (f : α → Nat) :
    total l (fun x => a*f x)=a*total l f := by
  induction l with
  | nil => simp [total]
  | cons x l ih => simp only [cons_total,ih,Nat.mul_add]

private theorem ext_total {α : Type} (l : List α) (f g : α → Nat)
    (he : ∀ x∈l, f x=g x) : total l f=total l g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [cons_total,cons_total,he x List.mem_cons_self,ih (fun y h => he y (List.mem_cons_of_mem x h))]

private theorem twice_mul (a b : Nat) : a*b+a*b≤a*a+b*b := by
  have aux (x d : Nat) : x*(x+d)+x*(x+d)≤x*x+(x+d)*(x+d) := by
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm d x]
    omega
  by_cases h : a≤b
  · obtain ⟨d,eq⟩ := Nat.exists_eq_add_of_le h
    rw [eq]; exact aux _ _
  · obtain ⟨d,eq⟩ := Nat.exists_eq_add_of_le (show b≤a by omega)
    have := aux b d
    rw [eq,Nat.mul_comm (b+d) b,Nat.add_comm ((b+d)*(b+d))]
    exact this

private theorem cross_sum {α : Type} (xs : List α) (f : α → Nat) (a : Nat) :
    a*total xs f+a*total xs f ≤ xs.length*(a*a)+total xs (fun x => f x*f x) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have h := twice_mul a (f x)
    simp only [cons_total,Nat.mul_add,List.length_cons,Nat.succ_mul]
    omega

/-- Finite Cauchy–Schwarz over naturals with no division and arbitrary list weights. -/
theorem finite_cauchy {α : Type} (xs : List α) (f : α → Nat) :
    total xs f*total xs f ≤ xs.length*total xs (fun x => f x*f x) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have hh := cross_sum xs f (f x)
    simp only [cons_total,Nat.add_mul,Nat.mul_add,List.length_cons,Nat.succ_mul,
      Nat.mul_comm (total xs f) (f x)]
    omega

/-- Window labels run from 0 up to N-1. A mark x belongs to labels x through x+r-1. -/
def labels : Nat → List Nat
  | 0 => []
  | n+1 => n::labels n

private theorem labels_length (n : Nat) : (labels n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [labels,ih]

private def inBand (a b t : Nat) : Nat := if a≤t ∧ t<b then 1 else 0

private theorem band_total (N a b : Nat) :
    total (labels N) (inBand a b)=min b N-min a N := by
  induction N with
  | zero => simp [labels,total]
  | succ n ih =>
    simp only [labels,cons_total,ih,inBand]
    split <;> omega

def distance (x y : Nat) := max x y-min x y

def countAt (xs : List Nat) (r t : Nat) := total xs (fun x => inBand x (x+r) t)

/-- Weighted sum over unordered pairs of list positions. -/
def pairWeight (r : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => total xs (fun y => r-distance x y)+pairWeight r xs

private theorem band_pair (x y r t : Nat) :
    inBand x (x+r) t * inBand y (y+r) t = inBand (max x y) (min (x+r) (y+r)) t := by
  unfold inBand
  split <;> split <;> split <;> omega

private theorem overlap (M r x y : Nat) (hx : x<M) (hy : y<M) :
    total (labels (M+r-1)) (fun t => inBand x (x+r) t * inBand y (y+r) t)
       = r-distance x y := by
  rw [ext_total _ _ _ (fun t _ => band_pair x y r t),band_total]
  unfold distance
  omega

private theorem cross_at (M r x : Nat) (xs : List Nat) (hx : x<M)
    (hb : ∀ y∈xs, y<M) :
    total (labels (M+r-1)) (fun t => inBand x (x+r) t*countAt xs r t) =
      total xs (fun y => r-distance x y) := by
  induction xs with
  | nil =>
    change total _ (fun t => inBand x (x+r) t*0)=0
    simp only [Nat.mul_zero,zero_total]
  | cons y xs ih =>
    have ht := ih (fun z hz => hb z (List.mem_cons_of_mem y hz))
    have he t : inBand x (x+r) t*countAt (y::xs) r t =
        inBand x (x+r) t*inBand y (y+r) t + inBand x (x+r) t*countAt xs r t :=
      Nat.mul_add _ _ _
    rw [ext_total _ _ _ (fun t _ => he t),add_total,overlap _ _ _ _ hx (hb y List.mem_cons_self),
      ht,cons_total]

/-- Exact total occupancy over all sliding integer windows. -/
theorem first_moment (M r : Nat) (xs : List Nat) (hb : ∀ x∈xs, x<M) :
    total (labels (M+r-1)) (countAt xs r)=xs.length*r := by
  induction xs with
  | nil =>
    change total _ (fun _ => 0)=0*r
    rw [zero_total,Nat.zero_mul]
  | cons x xs ih =>
    have ht := ih fun z hz => hb z (List.mem_cons_of_mem x hz)
    have hu := hb x List.mem_cons_self
    have a : total (labels (M+r-1)) (inBand x (x+r))=r := by rw [band_total]; omega
    change total _ (fun t => inBand x (x+r) t+countAt xs r t)=_
    rw [add_total,a,ht,List.length_cons,Nat.succ_mul,Nat.add_comm]

/-- Exact second moment: each diagonal occurrence contributes r, and each
unordered pair at distance d contributes twice the truncated weight r-d. -/
theorem second_moment (M r : Nat) (xs : List Nat) (hb : ∀ x∈xs, x<M) :
    total (labels (M+r-1)) (fun t => countAt xs r t*countAt xs r t)
      = xs.length*r+2*pairWeight r xs := by
  induction xs with
  | nil =>
    change total _ (fun _ => 0)=0*r+2*0
    rw [zero_total,Nat.zero_mul,Nat.mul_zero,Nat.zero_add]
  | cons x xs ih =>
    have bound (z : Nat) (hz : z∈xs) := hb z (List.mem_cons_of_mem x hz)
    have hx := hb x List.mem_cons_self
    have ht := ih bound
    have hh := cross_at M r x xs hx bound
    let bit := inBand x (x+r)
    have a : total (labels (M+r-1)) bit=r := by change total _ (inBand x (x+r))=_; rw [band_total]; omega
    have expand (t : Nat) : countAt (x::xs) r t * countAt (x::xs) r t =
        bit t + (2*(bit t*countAt xs r t) + countAt xs r t*countAt xs r t) := by
      change (bit t+countAt xs r t)*(bit t+countAt xs r t)=_
      have bitSq : bit t*bit t=bit t := by unfold bit inBand; split <;> decide
      simp only [Nat.add_mul,Nat.mul_add,bitSq,Nat.mul_comm (countAt xs r t) (bit t),Nat.two_mul]
      omega
    rw [ext_total _ _ _ (fun t _ => expand t),add_total,add_total,mul_total,a,ht]
    change r+(2*total _ (fun t => inBand x (x+r) t*countAt xs r t)+_) = _
    rw [hh,pairWeight,List.length_cons,Nat.succ_mul xs.length r,Nat.mul_add]
    omega

/-- Unconditional sliding-window pair inequality for any list of marks in
an interval of M consecutive integers. The list is normalized to [0,M). -/
theorem window_pair_bound (M r : Nat) (xs : List Nat) (hb : ∀ x∈xs, x<M) :
    (xs.length*r)*(xs.length*r) ≤ (M+r-1)*(xs.length*r+2*pairWeight r xs) := by
  have c := finite_cauchy (labels (M+r-1)) (countAt xs r)
  rwa [first_moment _ _ _ hb,second_moment _ _ _ hb,labels_length] at c

private theorem shifted_pairWeight (r start : Nat) (xs : List Nat)
    (lower : ∀ x∈xs, start≤x) :
    pairWeight r (xs.map (fun x => x-start))=pairWeight r xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := lower x List.mem_cons_self
    have hy (y : Nat) (h : y∈xs) := lower y (List.mem_cons_of_mem x h)
    rw [List.map_cons,pairWeight,pairWeight,ih hy]
    apply congrArg (fun n => n+pairWeight r xs)
    change ((xs.map (fun y => y-start)).map (fun y => r-distance (x-start) y)).sum=_
    rw [List.map_map]
    apply ext_total
    intro y h
    have := hy y h
    change r-distance (x-start) (y-start)=r-distance x y
    unfold distance
    omega

/-- Translation-invariant form for marks supplied in their original coordinates. -/
theorem window_pair_bound_interval (M r start : Nat) (xs : List Nat)
    (hb : ∀ x∈xs, start≤x ∧ x<start+M) :
    (xs.length*r)*(xs.length*r) ≤ (M+r-1)*(xs.length*r+2*pairWeight r xs) := by
  have h := window_pair_bound M r (xs.map (fun x => x-start)) (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    have := hb x hx
    omega)
  rwa [List.length_map,shifted_pairWeight _ _ _ (fun x hx => (hb x hx).1)] at h

/-- Cancel the positive window width after inserting an upper bound on the
occupied and missing triangular weights. The packing bound is a separate input. -/
theorem cancel_window_width {s r L W u : Nat} (hr : 0<r)
    (moment : (s*r)*(s*r)≤L*(s*r+2*W))
    (packing : 2*W+r*u≤r*(r-1)) :
    r*(s*s)+L*u≤L*(s+(r-1)) := by
  have h : (s*r)*(s*r)+L*(r*u)≤L*(s*r+r*(r-1)) := calc
    _ ≤ L*(s*r+2*W)+L*(r*u) := Nat.add_le_add_right moment _
    _ = L*(s*r+(2*W+r*u)) := by simp only [Nat.mul_add]; omega
    _ ≤ _ := Nat.mul_le_mul_left L (Nat.add_le_add_left packing _)
  apply Nat.le_of_mul_le_mul_left (c:=r) _ hr
  calc
    r*(r*(s*s)+L*u) = (s*r)*(s*r)+L*(r*u) := by
      simp only [Nat.mul_add,Nat.mul_left_comm,Nat.mul_comm]
    _ ≤ L*(s*r+r*(r-1)) := h
    _ = r*(L*(s+(r-1))) := by
      simp only [Nat.mul_add,Nat.mul_left_comm,Nat.mul_comm]

end Erdos39.DenseWindowMoments
