module
prelude
public import RationalPowerOrder

@[expose] public section
namespace Erdos41.OrderedSumCheck
open RationalPowerOrder

/-- Nondecreasing words of a prescribed length with every entry in row. -/
def words (row : List Nat) : Nat → Nat → List (List Nat)
  | 0,_ => [[]]
  | k+1,lo => (row.filter (fun a => lo≤a)).flatMap (fun a =>
      (words row k a).map (List.cons a))

/-- The same enumeration computed directly on sums. -/
def sums (row : List Nat) : Nat → Nat → List Nat
  | 0,_ => [0]
  | k+1,lo => (row.filter (fun a => lo≤a)).flatMap (fun a =>
      (sums row k a).map (Nat.add a))

private theorem sums_eq (row : List Nat) (h lo : Nat) :
    (words row h lo).map List.sum=sums row h lo := by
  induction h generalizing lo with
  | zero => rfl
  | succ h ih =>
    simp only [words,sums,List.map_flatMap]
    congr 1
    funext a
    rw [←ih a]
    simp [List.map_map,Function.comp_def]

private theorem word_mem (row u : List Nat) (lo : Nat)
    (ok : ∀ a∈u, a∈row) (above : ∀ a∈u, lo≤a)
    (inc : u.Pairwise (·≤·)) : u∈words row u.length lo := by
  induction u generalizing lo with
  | nil => simp [words]
  | cons a u ih =>
    obtain ⟨next,sorted⟩ := List.pairwise_cons.mp inc
    have suffix := ih a (fun x hx => ok x (by simp [hx])) next sorted
    apply List.mem_flatMap.mpr
    refine ⟨a,List.mem_filter.mpr ⟨ok a (by simp),by simpa using above a (by simp)⟩,?_⟩
    exact List.mem_map.mpr ⟨u,suffix,rfl⟩

private theorem representative (row u : List Nat) (h : Nat)
    (ok : ∀ a∈u, a∈row) (sz : u.length=h) : ∃ v∈words row h 0, v.Perm u := by
  let cmp (a b : Nat) := decide (a≤b)
  let v := u.mergeSort cmp
  have perm : v.Perm u := List.mergeSort_perm u cmp
  have sorted : v.Pairwise (·≤·) := by
    have s := List.pairwise_mergeSort (le := cmp)
      (fun a b c ab bc => by simp [cmp] at * <;> omega)
      (fun a b => by simp [cmp] <;> omega) u
    simpa [cmp,v] using s
  refine ⟨v,?_,perm⟩
  rw [←perm.length_eq.trans sz]
  exact word_mem row v 0 (fun a ha => ok a (perm.mem_iff.mp ha))
    (fun _ _ => Nat.zero_le _) sorted

private theorem restricted_injective {α : Type} (f : α → Nat) (xs : List α)
    (ok : (xs.map f).Nodup) (a b : α) (ha : a∈xs) (hb : b∈xs) (eq : f a=f b) : a=b := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp ok
    rcases List.mem_cons.mp ha with rfl|hat
    · rcases List.mem_cons.mp hb with rfl|hbt
      · rfl
      · exfalso
        apply fresh
        rw [eq]
        exact List.mem_map.mpr ⟨b,hbt,rfl⟩
    · rcases List.mem_cons.mp hb with rfl|hbt
      · exfalso
        apply fresh
        rw [←eq]
        exact List.mem_map.mpr ⟨a,hat,rfl⟩
      · exact ih nd hat hbt

def increasingFrom (v : Nat) : List Nat → Bool
  | [] => true
  | a::xs => decide (v<a) && increasingFrom a xs

def strictlyIncreasing : List Nat → Bool
  | [] => true
  | a::xs => increasingFrom a xs

private theorem increasing_sound (a : Nat) (xs : List Nat) (pass : increasingFrom a xs=true) :
    (a::xs).Pairwise (·<·) := by
  induction xs generalizing a with
  | nil => simp
  | cons b xs ih =>
    obtain ⟨lt,tail⟩ := Bool.and_eq_true_iff.mp pass
    have ab : a<b := of_decide_eq_true lt
    have sorted := ih b tail
    apply List.pairwise_cons.mpr
    refine ⟨?_,sorted⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ab
    · exact Nat.lt_trans ab ((List.pairwise_cons.mp sorted).1 x hx)

def check (row : List Nat) (h : Nat) : Bool :=
  strictlyIncreasing ((sums row h 0).mergeSort (fun a b => decide (a≤b)))

theorem certified (row : List Nat) (h : Nat) (pass : check row h=true) :
    BH h (fun x => x∈row) := by
  let xs := sums row h 0
  let cmp (a b : Nat) := decide (a≤b)
  let seq := xs.mergeSort cmp
  have perm : seq.Perm xs := List.mergeSort_perm xs cmp
  have strict : seq.Pairwise (·<·) := by
    change strictlyIncreasing seq=true at pass
    cases eq : seq with
    | nil => simp
    | cons a us =>
      rw [eq] at pass
      exact increasing_sound a us pass
  have nd : (sums row h 0).Nodup := perm.nodup (strict.imp (fun {a b} lt => Nat.ne_of_lt lt))
  rw [←sums_eq] at nd
  intro u v hu hv zu zv eq
  obtain ⟨a,ha,pa⟩ := representative row u h hu zu
  obtain ⟨b,hb,pb⟩ := representative row v h hv zv
  have same := restricted_injective List.sum _ nd a b ha hb (pa.sum_nat.trans (eq.trans pb.sum_nat.symm))
  subst b
  exact pa.symm.trans pb

end Erdos41.OrderedSumCheck
#print axioms Erdos41.OrderedSumCheck.certified
