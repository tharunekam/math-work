module

prelude
public import PrefixTransplant

@[expose] public section

namespace Erdos41.SortedTripleMask

/-- Canonical triples with fixed smallest entry. -/
def block (row : List Nat) (a : Nat) : List (List Nat) :=
  (row.filter (fun b => a ≤ b)).flatMap (fun b =>
    (row.filter (fun c => b ≤ c)).map (fun c => [a,b,c]))

def triples (row : List Nat) : List (List Nat) := row.flatMap (block row)

/-- A repeated sum is rejected immediately. Successful runs return the union
of the initial occupied mask and the bits indexed by the input. -/
def run (seen : Nat) : List Nat → Option Nat
  | [] => some seen
  | x::xs => if seen.testBit x then none else run (seen ||| (1 <<< x)) xs

theorem run_append (s : Nat) (xs ys : List Nat) :
    run s (xs++ys) = (run s xs).bind (fun t => run t ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => cases h : s.testBit x <;> simp [run,h,ih]

private theorem run_sound {s t : Nat} {xs : List Nat} (h : run s xs=some t) :
    xs.Nodup ∧ ∀ x ∈ xs, s.testBit x=false := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    cases hx : s.testBit x with
    | true => simp [run,hx] at h
    | false =>
      have tail := ih (s := s ||| (1 <<< x)) (by simpa [run,hx] using h)
      have fresh : x ∉ xs := by
        intro hm
        have hf := tail.2 x hm
        simp [Nat.testBit_or,Nat.testBit_shiftLeft] at hf
      refine ⟨List.nodup_cons.mpr ⟨fresh,tail.1⟩, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hm
      · exact hx
      · have hf := tail.2 y hm
        rw [Nat.testBit_or] at hf
        exact (Bool.or_eq_false_iff.mp hf).1

/-- A successful occupied-mask scan certifies that its input contained no duplicate. -/
theorem nodup_of_run {s t : Nat} {xs : List Nat} (h : run s xs=some t) : xs.Nodup :=
  (run_sound h).1

private theorem map_injective {α : Type} (f : α → Nat) {l : List α}
    (hd : (l.map f).Nodup) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (he : f a=f b) : a=b := by
  induction l with
  | nil => simp at ha
  | cons c cs ih =>
    obtain ⟨hh,ht⟩ := List.nodup_cons.mp hd
    rcases List.mem_cons.mp ha with rfl | hat
    · rcases List.mem_cons.mp hb with rfl | hbt
      · rfl
      · exfalso
        apply hh
        rw [he]
        exact List.mem_map.mpr ⟨b,hbt,rfl⟩
    · rcases List.mem_cons.mp hb with rfl | hbt
      · exfalso
        apply hh
        rw [← he]
        exact List.mem_map.mpr ⟨a,hat,rfl⟩
      · exact ih ht hat hbt

private theorem form (u : List Nat) (hl : u.length=3) : ∃ a b c, u=[a,b,c] := by
  cases u with
  | nil => simp at hl
  | cons a l =>
    cases l with
    | nil => simp at hl
    | cons b l =>
      cases l with
      | nil => simp at hl
      | cons c l =>
        cases l with
        | nil => exact ⟨a,b,c,rfl⟩
        | cons d l => simp only [List.length_cons] at hl; omega

private theorem representative (row u : List Nat)
    (hu : PrefixTransplant.Supported (fun x => x ∈ row) u) (hl : u.length=3) :
    ∃ t ∈ triples row, t.Perm u := by
  let cmp (a b : Nat) := decide (a ≤ b)
  have perm := List.mergeSort_perm u cmp
  have hlen : (u.mergeSort cmp).length=3 := perm.length_eq.trans hl
  obtain ⟨a,b,c,he⟩ := form _ hlen
  have sorted : (u.mergeSort cmp).Pairwise (· ≤ ·) := by
    have hh := List.pairwise_mergeSort (le := cmp)
      (fun a b c hab hbc => by simp [cmp] at * <;> omega)
      (fun a b => by simp [cmp] <;> omega) u
    simpa [cmp] using hh
  rw [he] at sorted perm
  have hpair := List.pairwise_cons.mp sorted
  have hab := hpair.1 b (by simp)
  have hbc := (List.pairwise_cons.mp hpair.2).1 c (by simp)
  have mem (x : Nat) (hx : x ∈ [a,b,c]) : x ∈ row := hu _ (perm.mem_iff.mp hx)
  refine ⟨[a,b,c],List.mem_flatMap.mpr ⟨a,mem _ (by simp),?_⟩,perm⟩
  refine List.mem_flatMap.mpr ⟨b,List.mem_filter.mpr ⟨mem _ (by simp),by simpa using hab⟩,?_⟩
  exact List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨mem _ (by simp),by simpa using hbc⟩,rfl⟩

/-- Any independent certificate of pairwise distinct canonical sums proves B₃. -/
theorem b3_of_nodup (row : List Nat) (hd : ((triples row).map List.sum).Nodup) :
    PrefixTransplant.B3 (fun x => x ∈ row) := by
  intro u v hu hv hlu hlv he
  obtain ⟨a,ha,pa⟩ := representative row u hu hlu
  obtain ⟨b,hb,pb⟩ := representative row v hv hlv
  have eq := map_injective List.sum hd ha hb (pa.sum_nat.trans (he.trans pb.sum_nat.symm))
  subst b
  exact pa.symm.trans pb

theorem b3_of_run (row : List Nat) {final : Nat}
    (hc : run 0 ((triples row).map List.sum)=some final) :
    PrefixTransplant.B3 (fun x => x ∈ row) :=
  b3_of_nodup row (run_sound hc).1

theorem b3_of_pass (row : List Nat)
    (hp : (run 0 ((triples row).map List.sum)).isSome=true) :
    PrefixTransplant.B3 (fun x => x ∈ row) := by
  cases h : run 0 ((triples row).map List.sum) with
  | none => simp [h] at hp
  | some t => exact b3_of_run row h

theorem block_step (f : Nat → List (List Nat)) {a s t u : Nat} {xs : List Nat}
    (h₁ : run s ((f a).map List.sum)=some t)
    (h₂ : run t ((xs.flatMap f).map List.sum)=some u) :
    run s (((a::xs).flatMap f).map List.sum)=some u := by
  rw [List.flatMap_cons,List.map_append,run_append,h₁]
  exact h₂

end Erdos41.SortedTripleMask
#print axioms Erdos41.SortedTripleMask.b3_of_nodup
#print axioms Erdos41.SortedTripleMask.b3_of_run
