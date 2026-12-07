prelude
import ArcOriginFrequency
import Init.Data.List.Impl
import Init.Data.List.Nat.TakeDrop

namespace Erdos39.CircularWindowSelection

open Erdos39.ArcOriginSelection

private def bare (u : Nat) : Arc := ⟨u, [], List.nodup_nil, []⟩

private theorem bare_filter (xs : List Nat) (f : Nat → Bool) :
    ((xs.map bare).filter (fun a => f a.origin)).length=(xs.filter f).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : f x <;> simp [bare, hx, ih]

private theorem freq (q s w : Nat) (hs : s<q) (hw : w≤q) :
    ((originList q).filter (accepts q s w)).length=w := by
  have h := exact_origin_frequency q s w hs hw bare (fun _ => rfl)
  rwa [bare_filter] at h

private theorem sum_zero (xs : List Nat) : total (fun _ => 0) xs=0 := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp [total, ih]

private theorem sum_test (xs : List Nat) (f : Nat → Bool) (g : Nat → Nat) :
    total (fun u => (if f u then 1 else 0)+g u) xs=(xs.filter f).length+total g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : f x <;> simp [total,h,ih] <;> omega

def eligible (q w : Nat) (value : Nat → Nat) (xs : List Nat) (u : Nat) : List Nat :=
  xs.filter (fun x => accepts q (value x % q) w u)

theorem incidence_count (q w : Nat) (value : Nat → Nat) (xs : List Nat) (hq : 0<q) (hw : w≤q) :
    total (fun u => (eligible q w value xs u).length) (originList q)=xs.length*w := by
  induction xs with
  | nil => simpa only [eligible,List.filter_nil,List.length_nil,Nat.zero_mul] using sum_zero (originList q)
  | cons x xs ih =>
    let f := accepts q (value x%q) w
    have step : (fun u => (eligible q w value (x::xs) u).length) =
        (fun u => (if f u then 1 else 0)+(eligible q w value xs u).length) := by
      funext u
      change ((x::xs).filter _).length = (if accepts q (value x%q) w u then 1 else 0)+_
      cases h : accepts q (value x%q) w u <;> simp [eligible,h,Nat.add_comm]
    rw [step, sum_test, freq _ _ _ (Nat.mod_lt _ hq) hw, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

private def best (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if f n>f (best f n) then n else best f n

private theorem best_bound (f : Nat → Nat) {n : Nat} (hn : 0<n) : best f n<n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [best]
    split
    · omega
    · cases n with
      | zero => exact Nat.zero_lt_succ 0
      | succ m => have := ih (by omega); omega

private theorem best_max (f : Nat → Nat) {i n : Nat} (hi : i<n) : f i≤f (best f n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [best]
    by_cases he : i=n
    · subst i; split <;> omega
    · have := ih (by omega)
      split <;> omega

private theorem origin_mem {u n : Nat} (hu : u∈originList n) : u<n := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rcases List.mem_cons.mp hu with he | ht
    · omega
    · have := ih ht; omega

private theorem bounded_total (us : List Nat) (f : Nat → Nat) (m : Nat)
    (h : ∀ u∈us, f u≤m) : total f us≤us.length*m := by
  induction us with
  | nil => simp [total]
  | cons u us ih =>
    have ht := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    have hh := h u List.mem_cons_self
    simp only [total, List.length_cons, Nat.succ_mul]
    omega

/-- Scan origins from zero, retaining the previous best in case of a tie. -/
def winner (q w : Nat) (value : Nat → Nat) (xs : List Nat) :=
  best (fun u => (eligible q w value xs u).length) q

theorem winner_spec (q w : Nat) (value : Nat → Nat) (xs : List Nat) (hq : 0<q) (hw : w≤q) :
    winner q w value xs < q ∧
    (xs.length*w+q-1)/q ≤ (eligible q w value xs (winner q w value xs)).length := by
  let f := fun u => (eligible q w value xs u).length
  have c := incidence_count q w value xs hq hw
  have h := bounded_total (originList q) f (f (best f q)) (fun u hu => best_max f (origin_mem hu))
  change total (fun u => (eligible q w value xs u).length) (originList q) ≤ _ at h
  rw [c,originList_length,Nat.mul_comm q] at h
  refine ⟨best_bound f hq,?_⟩
  apply (Nat.div_le_iff_le_mul hq).2
  change _ ≤ f (best f q)*q+q-1
  omega

end Erdos39.CircularWindowSelection
