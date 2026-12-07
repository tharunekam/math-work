prelude
import PeakExtension
import Init.Data.List.Range
import Init.Data.List.Pairwise
import Init.Data.List.Erase
import Init.Data.List.Lemmas
import Init.Data.Nat.Div.Lemmas

namespace Erdos39.UnspentAdjacentGaps
open PeakExtension

def represented (old : List Nat) (d : Nat) : Prop := ∃ a∈old, ∃ b∈old, a<b ∧ b-a=d

private def occupied (old : List Nat) (d : Nat) : Bool :=
  old.any (fun a => old.any (fun b => decide (a<b ∧ b-a=d)))

private theorem occupied_spec (old : List Nat) (d : Nat) :
    occupied old d=true ↔ represented old d := by
  simp [occupied,represented]

/-- Missing positive distances from 1 through h, inclusive. -/
def missing (old : List Nat) (h : Nat) : List Nat :=
  (List.range' 1 h).filter (fun d => !occupied old d)

theorem mem_missing {old : List Nat} {h d : Nat} :
    d∈missing old h ↔ 0<d ∧ d≤h ∧ ¬represented old d := by
  rw [missing,List.mem_filter]
  constructor
  · rintro ⟨hr,hn⟩
    obtain ⟨i,hi,he⟩ := List.mem_range'.mp hr
    refine ⟨by omega,by omega,?_⟩
    intro rep
    simp [(occupied_spec _ _).mpr rep] at hn
  · rintro ⟨hp,hh,notrep⟩
    refine ⟨List.mem_range'.mpr ⟨d-1,by omega,by omega⟩,?_⟩
    cases he : occupied old d with
    | false => rfl
    | true => exact False.elim (notrep ((occupied_spec _ _).mp he))

private theorem range_nd (a n : Nat) : (List.range' a n).Nodup := by
  induction n generalizing a with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [List.range'_succ,List.nodup_cons]
    refine ⟨fun hx => ?_,ih _⟩
    obtain ⟨t,_,ht⟩ := List.mem_range'.mp hx
    omega

theorem missing_nodup (old : List Nat) (h : Nat) : (missing old h).Nodup :=
  List.Nodup.sublist List.filter_sublist (range_nd 1 h)

private def gapsFrom (x : Nat) : List Nat → List Nat
  | [] => []
  | y::ys => (y-x)::gapsFrom y ys

def adjacent : List Nat → List Nat
  | [] => []
  | x::xs => gapsFrom x xs

def small (ds : List Nat) (h : Nat) := ds.filter (fun d => decide (d≤h))
def large (ds : List Nat) (h : Nat) := ds.filter (fun d => decide (h<d))

private theorem endpoints {x : Nat} {xs : List Nat} (sorted : (x::xs).Pairwise (·<·))
    {d : Nat} (hd : d∈gapsFrom x xs) :
    ∃ a∈x::xs, ∃ b∈x::xs, a<b ∧ b-a=d := by
  induction xs generalizing x with
  | nil => simp [gapsFrom] at hd
  | cons y ys ih =>
    obtain ⟨sx,st⟩ := List.pairwise_cons.mp sorted
    rcases List.mem_cons.mp hd with eq|ht
    · exact ⟨x,List.mem_cons_self,y,List.mem_cons_of_mem _ List.mem_cons_self,
        sx _ List.mem_cons_self,eq.symm⟩
    · obtain ⟨a,ha,b,hb,hab,he⟩ := ih st ht
      exact ⟨a,List.mem_cons_of_mem _ ha,b,List.mem_cons_of_mem _ hb,hab,he⟩

private theorem distinct_from {S : Nat → Prop} (rule : Ruler S) {x : Nat} {xs : List Nat}
    (sorted : (x::xs).Pairwise (·<·)) (hs : ∀ t∈x::xs, S t) : (gapsFrom x xs).Nodup := by
  induction xs generalizing x with
  | nil => exact List.nodup_nil
  | cons y ys ih =>
    obtain ⟨sx,st⟩ := List.pairwise_cons.mp sorted
    have tail (a : Nat) (ha : a∈y::ys) := hs a (List.mem_cons_of_mem _ ha)
    apply List.nodup_cons.mpr
    refine ⟨?_,ih st tail⟩
    intro hd
    obtain ⟨a,ha,b,hb,hab,he⟩ := endpoints st hd
    have eq := (rule (hs x List.mem_cons_self) (tail y List.mem_cons_self)
      (tail a ha) (tail b hb) (sx y List.mem_cons_self) hab he.symm).1
    exact Nat.ne_of_lt (sx a ha) eq

private theorem length_from (x : Nat) (xs : List Nat) : (gapsFrom x xs).length=xs.length := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp only [gapsFrom,List.length_cons,ih]

private theorem span_from {x top : Nat} {xs : List Nat} (sorted : (x::xs).Pairwise (·<·))
    (bh : ∀ a∈x::xs, a≤top) : (gapsFrom x xs).sum≤top-x := by
  induction xs generalizing x with
  | nil => exact Nat.zero_le _
  | cons y ys ih =>
    obtain ⟨sx,st⟩ := List.pairwise_cons.mp sorted
    have hi := ih st (fun a ha => bh a (List.mem_cons_of_mem x ha))
    have hs := sx y List.mem_cons_self
    have hy := bh y (List.mem_cons_of_mem x List.mem_cons_self)
    change (y-x)+(gapsFrom y ys).sum≤top-x
    omega

private theorem partition (ds : List Nat) (h : Nat) :
    (small ds h).length+(large ds h).length=ds.length ∧
    (h+1)*(large ds h).length≤(large ds h).sum ∧ (large ds h).sum≤ds.sum := by
  induction ds with
  | nil => exact ⟨rfl,Nat.le_refl _,Nat.le_refl _⟩
  | cons x xs ih =>
    by_cases hi : x≤h
    · have hn : ¬h<x := by omega
      have ss : small (x::xs) h=x::small xs h := by simp [small,hi]
      have ll : large (x::xs) h=large xs h := by simp [large,hn]
      rw [ss,ll,List.length_cons,List.length_cons,List.sum_cons]
      omega
    · have hl : h<x := by omega
      have ss : small (x::xs) h=small xs h := by simp [small,hi]
      have ll : large (x::xs) h=x::large xs h := by simp [large,hl]
      simp only [ss,ll,List.length_cons,List.sum_cons,Nat.mul_add,Nat.mul_one]
      omega

private theorem length_subset (xs ys : List Nat) (hd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length≤ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hd
    have hy := sub List.mem_cons_self
    have hl := List.length_erase_of_mem hy
    have hn := ih (ys.erase x) ht (by
      intro a ha
      apply (List.mem_erase_of_ne _).mpr (sub (List.mem_cons_of_mem _ ha))
      intro he
      exact hx (he ▸ ha))
    have hp := List.length_pos_of_mem hy
    simp only [List.length_cons]
    omega

/-- In an ambient Sidon set, genuinely new marks can use each spent
distance zero times and each remaining short adjacency at most once. -/
theorem small_budget {S : Nat → Prop} (rule : Ruler S) (old xs : List Nat) (h : Nat)
    (hsold : ∀ x∈old, S x) (sorted : xs.Pairwise (·<·))
    (fresh : ∀ x∈xs, S x ∧ x∉old) :
    (small (adjacent xs) h).length≤(missing old h).length := by
  cases xs with
  | nil => exact Nat.zero_le _
  | cons x ys =>
    have nd := distinct_from rule sorted (fun a ha => (fresh a ha).1)
    apply length_subset _ _ (List.Nodup.sublist List.filter_sublist nd)
    intro d hd
    obtain ⟨hm,ht⟩ := List.mem_filter.mp hd
    obtain ⟨a,ha,b,hb,hab,he⟩ := endpoints sorted hm
    apply mem_missing.mpr
    refine ⟨by omega,of_decide_eq_true ht,?_⟩
    rintro ⟨u,hu,v,hv,huv,eg⟩
    have eq := (rule (fresh a ha).1 (fresh b hb).1 (hsold u hu) (hsold v hv)
      hab huv (he.trans eg.symm)).1
    exact (fresh a ha).2 (eq ▸ hu)

/-- For a sorted list of new marks in one interval [L,L+X], the total
length is bounded by one endpoint, the unused short differences and the
number of disjoint gaps of size at least h+1 that fit in the interval. -/
theorem extension_bound {S : Nat → Prop} (rule : Ruler S) (old xs : List Nat) (L X h : Nat)
    (hsold : ∀ x∈old, S x) (sorted : xs.Pairwise (·<·))
    (fresh : ∀ x∈xs, S x ∧ x∉old) (band : ∀ x∈xs, L≤x ∧ x≤L+X) :
    (small (adjacent xs) h).length≤(missing old h).length ∧
    (large (adjacent xs) h).sum≤X ∧
    xs.length≤1+(missing old h).length+X/(h+1) := by
  have hs := small_budget rule old xs h hsold sorted fresh
  refine ⟨hs,?_⟩
  obtain ⟨hp,hl,ht⟩ := partition (adjacent xs) h
  cases xs with
  | nil => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | cons a ys =>
    have hz := span_from sorted (fun u hu => (band u hu).2)
    have lb := (band a List.mem_cons_self).1
    change (gapsFrom a ys).sum≤L+X-a at hz
    have allgap : (adjacent (a::ys)).sum≤X := by change (gapsFrom a ys).sum≤X; omega
    have upper := Nat.le_trans ht allgap
    have div : (large (adjacent (a::ys)) h).length≤X/(h+1) := by
      apply (Nat.le_div_iff_mul_le (by omega)).mpr
      rw [Nat.mul_comm]
      exact Nat.le_trans hl upper
    have eq : (adjacent (a::ys)).length=ys.length := length_from _ _
    simp only [List.length_cons]
    exact ⟨upper,by omega⟩

private theorem counted_partition (old xs : List Nat) :
    (xs.filter (fun x => decide (x∈old))).length+(xs.filter (fun x => decide (x∉old))).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : a∈old <;> simp [h] at * <;> omega

/-- Counting the old marks as well gives the interval bound for any sorted
list of marks of the entire extension. -/
theorem all_in_interval {S : Nat → Prop} (rule : Ruler S) (old xs : List Nat) (L X h : Nat)
    (hsold : ∀ x∈old, S x) (sorted : xs.Pairwise (·<·))
    (inside : ∀ x∈xs, S x) (band : ∀ x∈xs, L≤x ∧ x≤L+X) :
    xs.length≤old.length+1+(missing old h).length+X/(h+1) := by
  let past:=xs.filter (fun x => decide (x∈old))
  let fresh:=xs.filter (fun x => decide (x∉old))
  have hn : xs.Nodup := sorted.imp (fun h => Nat.ne_of_lt h)
  have smallold : past.length≤old.length :=
    length_subset past old (List.Nodup.sublist List.filter_sublist hn)
      (fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2)
  have newbudget := extension_bound rule old fresh L X h hsold (List.Pairwise.sublist List.filter_sublist sorted)
    (fun x hx => ⟨inside x (List.mem_filter.mp hx).1,of_decide_eq_true (List.mem_filter.mp hx).2⟩)
    (fun x hx => band x (List.mem_filter.mp hx).1)
  have count : past.length+fresh.length=xs.length := counted_partition _ _
  omega

end Erdos39.UnspentAdjacentGaps
