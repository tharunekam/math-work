import PrimeWindows

/- The ordered support pruning follows the registered A059958 search credited
to @anywheredoor. This form takes arbitrary prime counts and cutoffs. It keeps
the test function local so it can also be used in a one-file reduction. -/

namespace WilsonSortedWindow
open Finset

private theorem lower_product_of_sorted {xs ys : List ℕ} (sub : ys.Sublist xs)
    (sorted : xs.Pairwise (· ≤ ·)) : (xs.take ys.length).prod ≤ ys.prod := by
  induction sub with
  | slnil => simp
  | @cons ys xs a h ih =>
    have hs := List.pairwise_cons.mp sorted
    cases ys with
    | nil => simp
    | cons b tl =>
      have hlen := h.length_le
      have hk : tl.length < xs.length := by simpa using hlen
      apply le_trans _ (ih hs.2)
      rw [List.length_cons, List.take_succ_cons, List.prod_cons,
        List.take_succ_eq_append_getElem hk, List.prod_append, List.prod_singleton]
      rw [mul_comm a]
      exact Nat.mul_le_mul_left _ (hs.1 _ (List.getElem_mem _))
  | cons_cons a h ih =>
    have hs := List.pairwise_cons.mp sorted
    simp only [List.length_cons,List.take_succ_cons,List.prod_cons]
    exact Nat.mul_le_mul_left _ (ih hs.2)

private theorem ruled_out_leaf (bound : ℕ) (go : List ℕ → ℕ → ℕ → Bool)
    (at_zero : ∀ xs a, go xs 0 a = (List.range (bound/a)).all (fun i =>
      decide ((4*(a*(i+1))+1).sqrt^2 ≠ 4*(a*(i+1))+1)))
    {xs : List ℕ} {a q : ℕ} (apos : 0 < a) (qpos : 0 < q) (within : a*q ≤ bound)
    (checked : go xs 0 a=true) :
    decide ((4*(a*q)+1).sqrt^2 ≠ 4*(a*q)+1)=true := by
  have count : q ≤ bound/a := (Nat.le_div_iff_mul_le apos).2 (by simpa [Nat.mul_comm] using within)
  have member : q-1 ∈ List.range (bound/a) := List.mem_range.mpr (by omega)
  rw [at_zero,List.all_eq_true] at checked
  simpa only [Nat.sub_add_cancel qpos] using checked (q-1) member

private theorem ruled_out_sublist (bound : ℕ) (go : List ℕ → ℕ → ℕ → Bool)
    (at_zero : ∀ xs a, go xs 0 a = (List.range (bound/a)).all (fun i =>
      decide ((4*(a*(i+1))+1).sqrt^2 ≠ 4*(a*(i+1))+1)))
    (at_cons : ∀ p ps k a, go (p::ps) (k+1) a =
      if bound < a*((p::ps).take (k+1)).prod then true
      else go ps k (a*p) && go ps (k+1) a)
    {xs ys : List ℕ} (sub : ys.Sublist xs) (sorted : xs.Pairwise (· ≤ ·))
    (a q : ℕ) (apos : 0 < a*ys.prod) (qpos : 0 < q) (within : (a*ys.prod)*q ≤ bound)
    (checked : go xs ys.length a=true) :
    decide ((4*((a*ys.prod)*q)+1).sqrt^2 ≠ 4*((a*ys.prod)*q)+1)=true := by
  have low : a*ys.prod ≤ bound := (Nat.le_mul_of_pos_right _ qpos).trans within
  induction sub generalizing a with
  | slnil => simpa using ruled_out_leaf bound go at_zero (by simpa using apos) qpos (by simpa using within) checked
  | @cons ys xs p h ih =>
    have hs := List.pairwise_cons.mp sorted
    cases ys with
    | nil => simpa using ruled_out_leaf bound go at_zero (by simpa using apos) qpos (by simpa using within) checked
    | cons y ys =>
      have lo := lower_product_of_sorted (List.Sublist.cons p h) sorted
      have keep : ¬bound < a*((p::xs).take (ys.length+1)).prod :=
        not_lt_of_ge ((Nat.mul_le_mul_left a lo).trans low)
      rw [List.length_cons,at_cons,if_neg keep,Bool.and_eq_true] at checked
      exact ih hs.2 a apos within checked.2 low
  | cons_cons p h ih =>
    have hs := List.pairwise_cons.mp sorted
    have lo := lower_product_of_sorted (List.Sublist.cons_cons p h) sorted
    have keep := not_lt_of_ge ((Nat.mul_le_mul_left a lo).trans low)
    rw [List.length_cons] at keep
    rw [List.length_cons,at_cons,if_neg keep,Bool.and_eq_true] at checked
    simp only [List.prod_cons,←mul_assoc] at apos within low ⊢
    exact ih hs.2 (a*p) apos within checked.1 low

/-- A complete finite list of possible primes, the previous primorial and
a checked sorted-subset test rule out k distinct factors throughout [1,M]. -/
theorem no_count_sorted {k t u M m : ℕ} (xs : List ℕ)
    (many : ((range (t+1)).filter Nat.Prime).card=k-1)
    (limit : M*(M+1) < (u+1)*(∏ p ∈ (range (t+1)).filter Nat.Prime,p))
    (complete : (range (u+1)).filter Nat.Prime ⊆ xs.toFinset)
    (sorted : xs.Pairwise (· ≤ ·))
    (checked :
      let leaf := fun a : ℕ => (List.range (M*(M+1)/a)).all (fun i =>
        decide ((4*(a*(i+1))+1).sqrt^2 ≠ 4*(a*(i+1))+1))
      let go : List ℕ → ℕ → ℕ → Bool :=
        List.rec (motive := fun _ => ℕ → ℕ → Bool)
          (fun k a => match k with | 0 => leaf a | _+1 => true)
          (fun p ps next k a => match k with
            | 0 => leaf a
            | r+1 => if M*(M+1) < a*((p::ps).take (r+1)).prod then true
                     else next r (a*p) && next (r+1) a)
      go xs k 1=true)
    (pos : 1 ≤ m) (small : m ≤ M) : (m*(m+1)).primeFactors.card < k := by
  let leaf := fun a : ℕ => (List.range (M*(M+1)/a)).all (fun i =>
    decide ((4*(a*(i+1))+1).sqrt^2 ≠ 4*(a*(i+1))+1))
  let go : List ℕ → ℕ → ℕ → Bool :=
    List.rec (motive := fun _ => ℕ → ℕ → Bool)
      (fun k a => match k with | 0 => leaf a | _+1 => true)
      (fun p ps next k a => match k with
        | 0 => leaf a
        | r+1 => if M*(M+1) < a*((p::ps).take (r+1)).prod then true
                 else next r (a*p) && next (r+1) a)
  have zero : ∀ ps a, go ps 0 a = leaf a := by
    intro ps a
    cases ps <;> rfl
  have step (p : ℕ) (ps : List ℕ) (r a : ℕ) :
      go (p::ps) (r+1) a = if M*(M+1) < a*((p::ps).take (r+1)).prod then true
      else go ps r (a*p) && go ps (r+1) a := rfl
  change go xs k 1=true at checked
  by_contra! overshoot
  obtain ⟨S,sub,size⟩ := Finset.exists_subset_card_eq overshoot
  let D := ∏ p ∈ S,p
  have prime : ∀ p ∈ S,p.Prime := fun p hp => (Nat.mem_primeFactors.mp (sub hp)).1
  have div : D ∣ m*(m+1) := (Finset.prod_dvd_prod_of_subset S _ id sub).trans (m*(m+1)).prod_primeFactors_dvd
  have posN : 0 < m*(m+1) := by positivity
  have mono := Nat.mul_le_mul small (Nat.succ_le_succ small)
  have cap : D ≤ M*(M+1) := (Nat.le_of_dvd posN div).trans mono
  have all (p : ℕ) (hp : p ∈ S) : p ∈ xs := by
    apply List.mem_toFinset.mp
    apply complete
    refine mem_filter.mpr ⟨mem_range.mpr ?_,prime p hp⟩
    have eq : ((range (t+1)).filter Nat.Prime).card=(S.erase p).card := by
      rw [Finset.card_erase_of_mem hp,size,many]
    have lo := WilsonCRT.prime_prefix_le t (S.erase p) eq (fun z hz => prime z (mem_of_mem_erase hz))
    have recover : p*(∏ z ∈ S.erase p,z)=D := by
      change p*(∏ z ∈ S.erase p,z)=∏ z ∈ S,z
      nth_rw 2 [←Finset.insert_erase hp]
      rw [Finset.prod_insert (Finset.notMem_erase p S)]
    by_contra! outside
    have tooLarge := Nat.mul_le_mul outside lo
    rw [recover] at tooLarge
    exact (Nat.not_lt_of_ge (tooLarge.trans cap)) limit
  obtain ⟨q,eq⟩ := div
  have qpos : 0 < q := by
    by_contra! h
    have h0 : q=0 := by omega
    rw [h0,Nat.mul_zero] at eq
    omega
  let ys := S.sort (· ≤ ·)
  have length : ys.length=k := (S.length_sort _).trans size
  have product : ys.prod=D := by simpa [ys,D] using (List.prod_toFinset id (S.sort_nodup (· ≤ ·))).symm
  have subset : ys ⊆ xs := by
    intro p hp
    exact all p ((Finset.mem_sort _).mp hp)
  have ordered : ys.Sublist xs := List.sublist_of_subperm_of_pairwise
    ((S.sort_nodup _).subperm subset) (S.pairwise_sort _) sorted
  have result := ruled_out_sublist (M*(M+1)) go zero step ordered sorted 1 q
    (by rw [one_mul,product]; exact Finset.prod_pos fun p hp => (prime p hp).pos) qpos
    (by rwa [one_mul,product,←eq]) (by rwa [length])
  rw [one_mul,product,←eq,decide_eq_true_eq,show 4*(m*(m+1))+1=(2*m+1)^2 by ring,Nat.sqrt_eq'] at result
  exact result rfl

#print axioms no_count_sorted
end WilsonSortedWindow
