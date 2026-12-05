module

prelude
public import RootedFrontier

@[expose] public section

namespace Erdos41.FrontierSearch

/-- Test the predicate on all occupied offsets below 2^d. Empty intervals
are skipped before their two half-intervals are inspected. -/
def allBits (p : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, lo, m => if m=0 then true else p lo
  | d+1, lo, m =>
      if m=0 then true else
        let half := 2^d
        allBits p d lo (m % 2^half) && allBits p d (lo+half) (m >>> half)

private theorem at_bit (p : Nat → Bool) (d lo m i : Nat) (hi : i<2^d)
    (hm : m.testBit i=true) (h : allBits p d lo m=true) : p (lo+i)=true := by
  have nz : m ≠ 0 := by rintro rfl; simp at hm
  induction d generalizing lo m i with
  | zero =>
    have hz : i=0 := by simpa using hi
    simpa [allBits,nz,hz] using h
  | succ d ih =>
    let half := 2^d
    have hh : i<half+half := by simpa [half,Nat.pow_succ,Nat.mul_two] using hi
    have ab := Bool.and_eq_true_iff.mp (show (allBits p d lo (m % 2^half) &&
        allBits p d (lo+half) (m >>> half)) = true by simpa [allBits,nz,half] using h)
    by_cases small : i<half
    · have hit : (m % 2^half).testBit i=true := by simp [Nat.testBit_mod_two_pow,small,hm]
      exact ih lo _ i small hit ab.1 (by rintro he; simp [he] at hit)
    · have idx : half+(i-half)=i := by omega
      have hit : (m >>> half).testBit (i-half)=true := by simpa [Nat.testBit_shiftRight,idx] using hm
      have q := ih (lo+half) _ (i-half) (by change i-half<half; omega) hit ab.2
        (by rintro he; simp [he] at hit)
      simpa [Nat.add_assoc,idx] using q

def available (block : List Nat → Nat) (cap : Nat) (r : List Nat) : Nat :=
  let all := 2^(cap+1)-1
  all ^^^ (all &&& (RootedFrontier.lowerMask r ||| block r))

private theorem available_hit (block : List Nat → Nat) (cap : Nat) (r : List Nat) (x : Nat)
    (hcap : x ≤ cap) (above : ∀ a ∈ r, a<x) (hb : (block r).testBit x=false) :
    (available block cap r).testBit x=true := by
  have hlo : (RootedFrontier.lowerMask r).testBit x=false := by
    cases r with
    | nil => simp [RootedFrontier.lowerMask]
    | cons a as =>
      have ha := above a (by simp)
      simp [RootedFrontier.lowerMask,show ¬x<a+1 by omega]
  simp [available,show x<cap+1 by omega,hlo,hb]

/-- A checked finite list contains every new admissible element below the cap.
The list may include additional candidates. -/
theorem listed (block : List Nat → Nat) (cap : Nat) (r kids : List Nat) (x : Nat)
    (cover : allBits (fun y => kids.contains y) (cap.log2+1) 0 (available block cap r)=true)
    (hcap : x≤cap) (above : ∀ a ∈ r, a<x) (hb : (block r).testBit x=false) : x∈kids := by
  have hit := at_bit (fun y => kids.contains y) (cap.log2+1) 0 _ x
    (Nat.lt_of_le_of_lt hcap Nat.lt_log2_self) (available_hit _ _ _ _ hcap above hb) cover
  simpa using hit

/-- With no steps left, the present row is already a completed extension.
For a positive number of steps all admissible immediate descendants must die. -/
def empty (block : List Nat → Nat) (deadline : Nat → Nat) : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | k+1, depth, r =>
      let cap := deadline (depth+1)
      allBits (fun x => empty block deadline k (depth+1) (x::r))
        (cap.log2+1) 0 (available block cap r)

theorem refutes {P : Nat → Prop} (block : List Nat → Nat)
    (sound : ∀ r, PrefixTransplant.Supported P r → ∀ x, x ∉ r →
      (block r).testBit x=true → ¬P x) (deadline : Nat → Nat)
    (k depth : Nat) (r xs : List Nat) (he : empty block deadline k depth r=true)
    (hr : PrefixTransplant.Supported P r) (hxs : PrefixTransplant.Supported P xs)
    (hlen : xs.length=k) (hfit : RootedFrontier.Follows deadline depth r xs) : False := by
  induction k generalizing depth r xs with
  | zero => simp [empty] at he
  | succ k ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      obtain ⟨above,hcap,hf⟩ := hfit
      have hx := hxs x (by simp)
      have hnew : x ∉ r := fun h => Nat.lt_irrefl _ (above x h)
      have hb : (block r).testBit x=false := by
        cases h : (block r).testBit x with
        | false => rfl
        | true => exact False.elim (sound r hr x hnew h hx)
      have certified := at_bit (fun y => empty block deadline k (depth+1) (y::r))
        ((deadline (depth+1)).log2+1) 0 _ x
        (Nat.lt_of_le_of_lt hcap Nat.lt_log2_self) (available_hit _ _ r x hcap above hb) he
      apply ih (depth+1) (x::r) xs (by simpa using certified) _ _ (by simpa using hlen) hf
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hx
        · exact hr a ha
      · exact fun a ha => hxs a (List.mem_cons_of_mem _ ha)

end Erdos41.FrontierSearch
#print axioms Erdos41.FrontierSearch.listed
#print axioms Erdos41.FrontierSearch.refutes
