import Mathlib

/-!
# A signed, breadth-first Legendre recursion

At each prime each retained denominator d contributes a further term with
denominator d*p and the opposite coefficient. Terms whose quotient is at
most the cutoff stop immediately. The remaining list supplies the next
row, and the terminal survivor function can be any wheel.

The prime-divisibility bijection is adapted from the accepted A247824
certificate in PR 125387 (upstream blob 9b8cfcbb02906c12a8b0a857bf51089d6a14823b).
-/

namespace W844.SignedStages

open Finset

def selected (ps : List ℕ) (x : ℕ) : Finset ℕ :=
  (Icc 1 x).filter (fun n => ∀ p ∈ ps, ¬ p ∣ n)

theorem mem_selected {ps : List ℕ} {x n : ℕ} :
    n ∈ selected ps x ↔ (1 ≤ n ∧ n ≤ x) ∧ ∀ p ∈ ps, ¬ p ∣ n := by
  simp [selected]

def sift (ps : List ℕ) (x : ℕ) : ℤ := (selected ps x).card

theorem sift_step {p : ℕ} {ps : List ℕ} (hp : p.Prime)
    (hps : ∀ q ∈ ps, q.Prime ∧ q ≠ p) (x : ℕ) :
    sift (p :: ps) x = sift ps x - sift ps (x/p) := by
  have hsplit : selected (p :: ps) x = (selected ps x).filter (fun n => ¬ p ∣ n) := by
    ext n; simp [selected, List.mem_cons]; tauto
  have himage : (selected ps x).filter (fun n => p ∣ n) = (selected ps (x / p)).image (p * ·) := by
    ext n
    simp only [Finset.mem_filter, mem_selected, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨h1, hx⟩, hq⟩, ⟨m, rfl⟩⟩
      refine ⟨m, ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp at h1
        · exact hm
      · exact (Nat.le_div_iff_mul_le hp.pos).2 (by rw [mul_comm]; exact hx)
      · intro q hq' hdvd
        exact hq q hq' (dvd_mul_of_dvd_right hdvd p)
    · rintro ⟨m, ⟨⟨h1, hm⟩, hq⟩, rfl⟩
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, dvd_mul_right p m⟩
      · exact Nat.one_le_iff_ne_zero.2 (mul_ne_zero hp.ne_zero (by omega))
      · rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp.pos).1 hm
      · intro q hq' hdvd
        obtain ⟨hqp, hqne⟩ := hps q hq'
        rcases (Nat.Prime.dvd_mul hqp).1 hdvd with h | h
        · exact hqne ((Nat.prime_dvd_prime_iff_eq hqp hp).1 h)
        · exact hq q hq' h
  have hcard := Finset.card_filter_add_card_filter_not (s := selected ps x) (fun n => p ∣ n)
  rw [himage, Finset.card_image_of_injective _ (mul_right_injective₀ hp.ne_zero)] at hcard
  rw [← hsplit] at hcard
  unfold sift
  omega

abbrev Term := ℕ × ℤ

def value (x : ℕ) (f : ℕ → ℤ) : List Term → ℤ
  | [] => 0
  | (d, c) :: tail => c * f (x/d) + value x f tail

theorem value_append (x : ℕ) (f : ℕ → ℤ) (a b : List Term) :
    value x f (a ++ b) = value x f a + value x f b := by
  induction a with
  | nil => simp [value]
  | cons a tail ih =>
    rcases a with ⟨d,c⟩
    simp only [List.cons_append, value, ih]
    ring

def large (x bound p : ℕ) : List Term → List Term
  | [] => []
  | (d,c) :: tail =>
    if bound < x/(d*p) then (d*p, -c) :: large x bound p tail else large x bound p tail

def leaves (x bound p : ℕ) : List Term → List Term
  | [] => []
  | (d,c) :: tail =>
    if bound < x/(d*p) then leaves x bound p tail else (d*p, -c) :: leaves x bound p tail

theorem expand (x bound p : ℕ) (f g : ℕ → ℤ) (step : ∀ t, f t = g t - g (t/p))
    (terms : List Term) :
    value x f terms = value x g terms + value x g (large x bound p terms) +
      value x g (leaves x bound p terms) := by
  induction terms with
  | nil => simp [value, large, leaves]
  | cons item tail ih =>
    rcases item with ⟨d,c⟩
    by_cases b : bound < x/(d*p) <;>
      simp only [value, large, leaves, b, if_true, if_false, step, Nat.div_div_eq_div_mul] <;>
      rw [ih] <;> ring

def differences (base : ℕ → ℤ) : List ℕ → ℕ → ℤ
  | [], t => base t
  | p :: ps, t => differences base ps t - differences base ps (t/p)

def collect (x bound : ℕ) (base : ℕ → ℤ) : List ℕ → List Term → ℤ
  | [], terms => value x base terms
  | p :: ps, terms =>
    value x (differences base ps) (leaves x bound p terms) +
    collect x bound base ps (terms ++ large x bound p terms)

theorem collect_correct (x bound : ℕ) (base : ℕ → ℤ) (ps : List ℕ) (terms : List Term) :
    collect x bound base ps terms = value x (differences base ps) terms := by
  induction ps generalizing terms with
  | nil => rfl
  | cons p ps ih =>
    rw [collect, ih, value_append]
    have step (t : ℕ) : differences base (p :: ps) t =
        differences base ps t - differences base ps (t/p) := rfl
    rw [expand x bound p _ _ step terms]
    ring

theorem differences_sift (ps wheel : List ℕ) (unique : (ps ++ wheel).Nodup)
    (primes : ∀ p ∈ ps ++ wheel, Nat.Prime p) :
    differences (sift wheel) ps = sift (ps ++ wheel) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change (p :: (ps ++ wheel)).Nodup at unique
    obtain ⟨fresh, unique⟩ := List.nodup_cons.mp unique
    have tail : ∀ q ∈ ps ++ wheel, q.Prime := fun q h => primes q (List.mem_cons_of_mem p h)
    have hp := primes p List.mem_cons_self
    have others (q : ℕ) (mem : q ∈ ps ++ wheel) : q.Prime ∧ q ≠ p :=
      ⟨tail q mem, fun h => fresh (h ▸ mem)⟩
    funext t
    change differences (sift wheel) ps t - differences (sift wheel) ps (t/p) =
      sift (p :: (ps ++ wheel)) t
    rw [ih unique tail]
    exact (sift_step hp others t).symm

theorem exact_count (x bound : ℕ) (ps wheel : List ℕ) (unique : (ps ++ wheel).Nodup)
    (primes : ∀ p ∈ ps ++ wheel, Nat.Prime p) :
    collect x bound (sift wheel) ps [(1,1)] = ((selected (ps ++ wheel) x).card : ℤ) := by
  rw [collect_correct, differences_sift ps wheel unique primes]
  simp [value, sift]

/-- Cache each complete signed special-leaf sum. Its contract fixes the remaining
prime suffix and the entire current weighted list, including multiplicities. -/
def cached (x bound : ℕ) (base : ℕ → ℤ) (row : List ℕ → List Term → ℤ) :
    List ℕ → List Term → ℤ
  | [], terms => value x base terms
  | p :: ps, terms =>
    row ps (leaves x bound p terms) + cached x bound base row ps (terms ++ large x bound p terms)

theorem cached_correct (x bound : ℕ) (base : ℕ → ℤ) (row : List ℕ → List Term → ℤ)
    (certified : ∀ ps terms, row ps terms = value x (differences base ps) terms)
    (ps : List ℕ) (terms : List Term) :
    cached x bound base row ps terms = value x (differences base ps) terms := by
  have eq : cached x bound base row ps terms = collect x bound base ps terms := by
    induction ps generalizing terms with
    | nil => rfl
    | cons p ps ih => rw [cached, collect, certified, ih]
  exact eq.trans (collect_correct x bound base ps terms)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem concrete512 : collect 512 30 (sift [13,11,7,5,3,2]) [23,19,17] [(1,1)] = 89 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem concrete4096 : collect 4096 64 (sift [13,11,7,5,3,2]) [31,29,23,19,17] [(1,1)] = 616 := by
  decide +kernel

#print axioms cached_correct
#print axioms concrete512
#print axioms concrete4096
#print axioms sift_step
#print axioms expand
#print axioms collect_correct
#print axioms differences_sift
#print axioms exact_count

end W844.SignedStages
