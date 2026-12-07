import DiscardedPrefixes
import RetainedDivisors

namespace Fleet687.Rosser

/-- The parity and gate value after selecting k terms of one fixed charge c. -/
def afterSelections (parity : Bool) : ℕ → Bool
  | 0 => parity
  | k+1 => afterSelections (!parity) k

def bandHit (stop : Bool) (gate : Gate) (parity : Bool) (cost c k : ℕ) : Bool :=
  afterSelections parity k == stop && gate (cost+k*c) c

private theorem hit_one (stop : Bool) (gate : Gate) (parity : Bool) (cost c : ℕ) :
    bandHit stop gate parity cost c 1 = (!parity == stop && gate (cost+c) c) := by
  simp [bandHit, afterSelections]

private theorem hit_succ (stop : Bool) (gate : Gate) (parity : Bool) (cost c k : ℕ) :
    bandHit stop gate parity cost c (k+1) = bandHit stop gate (!parity) (cost+c) c k := by
  have same : cost+(k+1)*c = (cost+c)+k*c := by rw [Nat.succ_mul]; omega
  simp only [bandHit, afterSelections, same]

structure FirstHit (h : ℕ → Bool) (n : ℕ) : Prop where
  positive : 0<n
  chosen : h n = true
  earlier : ∀ i, 0<i → i<n → h i = false

private theorem first_one {h : ℕ → Bool} (yes : h 1 = true) : FirstHit h 1 :=
  ⟨by decide, yes, fun i pos small => False.elim (by omega)⟩

private theorem first_succ {h t : ℕ → Bool} {n : ℕ} (first : h 1=false)
    (shift : ∀ i, h (i+1)=t i) (old : FirstHit t n) : FirstHit h (n+1) := by
  refine ⟨by omega, (shift n).trans old.chosen, ?_⟩
  intro i pos small
  cases i with
  | zero => omega
  | succ j =>
    cases j with
    | zero => exact first
    | succ j => exact (shift (j+1)).trans (old.earlier (j+1) (by omega) (by omega))

private theorem clear_succ {h t : ℕ → Bool} {n : ℕ} (first : h 1=false)
    (shift : ∀ i, h (i+1)=t i) (old : ∀ i, 0<i → i≤n → t i=false) :
    ∀ i, 0<i → i≤n+1 → h i=false := by
  intro i pos small
  cases i with
  | zero => omega
  | succ j =>
    cases j with
    | zero => exact first
    | succ j => exact (shift (j+1)).trans (old (j+1) (by omega) (by omega))

private theorem first_clear (stop : Bool) (gate : Gate) (parity : Bool) (cost c : ℕ)
    (no : ¬ (!parity == stop && gate (cost+c) c)=true) :
    bandHit stop gate parity cost c 1=false := by
  cases e : bandHit stop gate parity cost c 1 with
  | false => rfl
  | true => exact False.elim (no ((hit_one stop gate parity cost c).symm.trans e))

variable {ι : Type*}

/-- Within a band, the first discarded rank is determined entirely by the
incoming parity and cost, independently of which distinct primes are chosen. -/
theorem cut_in_constant_band (stop : Bool) (gate : Gate) (charge : ι → ℕ) (c : ℕ)
    (ps : List ι) (flat : ∀ p ∈ ps, charge p=c) (parity : Bool) (cost : ℕ) {t : Cut ι}
    (member : t ∈ cuts stop gate charge ps parity cost) :
    FirstHit (bandHit stop gate parity cost c) t.1.length := by
  induction ps generalizing parity cost t with
  | nil => simp [cuts] at member
  | cons p rest ih =>
    have hc := flat p (List.mem_cons_self ..)
    have tail : ∀ q ∈ rest, charge q=c := fun q h => flat q (List.mem_cons_of_mem _ h)
    rw [cuts,List.mem_append] at member
    rcases member with skip | take
    · exact ih tail parity cost skip
    · by_cases yes : (!parity == stop && gate (cost+charge p) (charge p)) = true
      · have eq : t=([p],rest) := by simpa [yes] using take
        subst t
        apply first_one
        simpa only [hit_one, hc] using (show (!parity == stop && gate (cost+charge p) (charge p))=true from yes)
      · simp only [if_neg yes,List.mem_map] at take
        obtain ⟨old,found,rfl⟩ := take
        rw [hc] at found yes
        exact first_succ (first_clear stop gate parity cost c yes)
          (hit_succ stop gate parity cost c) (ih tail (!parity) (cost+c) found)

/-- Retained subsets pass all possible gate tests up to and including their rank. -/
theorem retained_in_constant_band (stop : Bool) (gate : Gate) (charge : ι → ℕ) (c : ℕ)
    (ps : List ι) (flat : ∀ p ∈ ps, charge p=c) (parity : Bool) (cost : ℕ) {t : List ι}
    (member : t ∈ retained stop gate charge ps parity cost) :
    ∀ i, 0<i → i≤t.length → bandHit stop gate parity cost c i=false := by
  induction ps generalizing parity cost t with
  | nil =>
    have empty : t=[] := by simpa [retained] using member
    subst t
    intro i pos bound
    simp at bound
    omega
  | cons p rest ih =>
    have hc := flat p (List.mem_cons_self ..)
    have tail : ∀ q ∈ rest, charge q=c := fun q h => flat q (List.mem_cons_of_mem _ h)
    rw [retained,List.mem_append] at member
    rcases member with skip | take
    · exact ih tail parity cost skip
    · by_cases yes : (!parity == stop && gate (cost+charge p) (charge p)) = true
      · simp [yes] at take
      · simp only [if_neg yes,List.mem_map] at take
        obtain ⟨old,found,rfl⟩ := take
        rw [hc] at found yes
        exact clear_succ (first_clear stop gate parity cost c yes)
          (hit_succ stop gate parity cost c) (ih tail (!parity) (cost+c) found)

theorem FirstHit.unique {h : ℕ → Bool} {n m : ℕ} (a : FirstHit h n) (b : FirstHit h m) :
    n=m := by
  rcases lt_trichotomy n m with small | equal | large
  · have wrong := (a.chosen.symm.trans (b.earlier n a.positive small))
    cases wrong
  · exact equal
  · have wrong := (b.chosen.symm.trans (a.earlier m b.positive large))
    cases wrong

end Fleet687.Rosser

#print axioms Fleet687.Rosser.cut_in_constant_band
#print axioms Fleet687.Rosser.retained_in_constant_band
#print axioms Fleet687.Rosser.FirstHit.unique
