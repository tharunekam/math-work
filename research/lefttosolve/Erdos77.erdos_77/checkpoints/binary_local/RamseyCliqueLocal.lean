prelude
import Init.Data.List.Lemmas
import RamseyLocalWalsh

namespace Erdos77LocalWalsh

open Erdos77Binary (Cube total origin)
open Erdos77SwitchRigidity (sum_const)
open Erdos77ExtensionRows (Table Mask Monochrome)
open Erdos77CliqueIndependence (opposite_intersection)

/-- Sum over the n single-vertex nonconstant Walsh characters. -/
def firstOrder : (n : Nat) → (Cube n → Int) → Int
  | 0,_ => 0
  | n+1,f => f (true,origin n)+firstOrder n (fun w => f (false,w))

private theorem order_zero_iff (n : Nat) (w : Cube n) : order n w=0 ↔ w=origin n := by
  induction n with
  | zero => cases w; exact ⟨fun _ => rfl,fun _ => rfl⟩
  | succ n ih =>
    rcases w with ⟨b,w⟩
    cases b
    · change order n w+0=0 ↔ (false,w)=(false,origin n)
      constructor
      · intro h; rw [(ih w).mp (by omega)]
      · intro h; exact (ih w).mpr (congrArg Prod.snd h)
    · change order n w+1=0 ↔ (true,w)=(false,origin n)
      exact ⟨fun h => by omega,fun h => ((by decide : true≠false) (congrArg Prod.fst h)).elim⟩

private theorem total_origin (n : Nat) (f : Cube n → Int) (off : ∀w,w≠origin n → f w=0) :
    total n f=f (origin n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have zero : (fun w : Cube n => f (true,w))=(fun _ => 0) :=
      funext (fun w => off (true,w) (fun z => (by decide : true≠false) (congrArg Prod.fst z)))
    change total n (fun w => f (false,w))+total n (fun w => f (true,w))=f (false,origin n)
    rw [zero,sum_const,Int.mul_zero,Int.add_zero]
    exact ih _ (fun w ne => off (false,w) (fun eq => ne (congrArg Prod.snd eq)))

theorem sparse_total (n : Nat) (f : Cube n → Int) (high : ∀w,2≤order n w → f w=0) :
    total n f=f (origin n)+firstOrder n f := by
  induction n with
  | zero => simp [total,origin,firstOrder]
  | succ n ih =>
    have low:=ih (fun w => f (false,w)) (fun w hw => high (false,w) (by simpa [order] using hw))
    have one:=total_origin n (fun w => f (true,w)) (by
      intro w ne
      have pos : 0<order n w := by have nz:=mt (order_zero_iff n w).mp ne; omega
      exact high (true,w) (by simp [order]; omega))
    change total n (fun w => f (false,w))+total n (fun w => f (true,w))=f (false,origin n)+
      (f (true,origin n)+firstOrder n (fun w => f (false,w)))
    rw [low,one]; omega

structure Term (n : Nat) where
  mask : Mask
  score : Cube n → Int

def sumScores (n : Nat) (L : List (Term n)) (x : Cube n) : Int :=
  match L with
  | [] => 0
  | e::es => e.score x+sumScores n es x

def InColor (n : Nat) (G : Table) (c : Bool) (L : List (Term n)) : Prop :=
  ∀ e : Term n, e ∈ L → Monochrome n G c e.mask ∧ Local n e.mask e.score

private theorem support_of_nonzero (n : Nat) (G : Table) (c : Bool) (L : List (Term n)) (w : Cube n)
    (valid : InColor n G c L) (nz : walsh n (sumScores n L) w≠0) : ∃ e : Term n, e ∈ L ∧ Supported n w e.mask := by
  induction L with
  | nil => exact (nz (walsh_zero n w)).elim
  | cons e es ih =>
    by_cases belongs : Supported n w e.mask
    · exact ⟨e,List.Mem.head _,belongs⟩
    · have eh:=local_walsh_zero n e.mask e.score w (valid e (List.Mem.head _)).2 belongs
      have tail : walsh n (sumScores n es) w≠0 := by
        change walsh n (fun x => e.score x+sumScores n es x) w≠0 at nz
        rwa [walsh_add,eh,Int.zero_add] at nz
      obtain ⟨v,hv,h⟩:=ih (fun z hz => valid z (List.mem_cons_of_mem _ hz)) tail
      exact ⟨v,List.mem_cons_of_mem _ hv,h⟩

/-- Opposite graph-clique supports have no common Walsh mode of order
two or higher, even for arbitrary real-space scores on each clique.
The integer form keeps every normalization exact. -/
theorem clique_local_covariance (n : Nat) (G : Table) (F H : List (Term n))
    (red : InColor n G true F) (blue : InColor n G false H) :
    (2:Int)^n*total n (fun x => sumScores n F x*sumScores n H x)=
      total n (sumScores n F)*total n (sumScores n H)+
        firstOrder n (fun w => walsh n (sumScores n F) w*walsh n (sumScores n H) w) := by
  let X:=sumScores n F
  let Y:=sumScores n H
  have vanish (w : Cube n) (large : 2≤order n w) : walsh n X w*walsh n Y w=0 := by
    by_cases ex : walsh n X w=0
    · simp [ex]
    · by_cases ey : walsh n Y w=0
      · simp [ey]
      · obtain ⟨a,ha,sa⟩:=support_of_nonzero n G true F w red ex
        obtain ⟨b,hb,sb⟩:=support_of_nonzero n G false H w blue ey
        have lo:=order_le_overlap n w a.mask b.mask sa sb
        have hi:=opposite_intersection n G a.mask b.mask (red a ha).1 (blue b hb).1
        omega
  have h:=sparse_total n (fun w => walsh n X w*walsh n Y w) vanish
  rw [walsh_parseval,walsh_origin,walsh_origin] at h
  exact h

end Erdos77LocalWalsh

#print axioms Erdos77LocalWalsh.sparse_total
#print axioms Erdos77LocalWalsh.clique_local_covariance
