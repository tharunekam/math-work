import OMAReductions.R_oeis_a359795_R1_H2_R3
import Mathlib

-- Reduction oeis-a359795.R1.H2.R3.H1.R1
-- Credit: @tharunekam

/-!
This refinement starts from the adjacent-support hypothesis in @kamijyojapan's
reduction of A359795. It proves the inequality for every odd exceptional support
in a narrow window when the missing indices between consecutive runs occur in
blocks of length at least two. The ordinary support is arbitrary.

The remaining cases are supports outside that window and supports inside it
with exactly one missing index between two present indices. The insertion
identity also appears in @jknollm's earlier cardinality reduction.
-/

namespace OMA.R_oeis_a359795_R1_H2_R3_H1_R1
open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ s t : Finset ℕ, Odd s.card → Odd t.card →
    (∃ i ∈ t, i+1 ∈ t) →
    (¬ ∃ r : ℕ, 1 ≤ r ∧ ∀ i ∈ t, r ≤ i ∧ i ≤ 2*r) →
    (∑ I ∈ s.powerset, I.card.factorial * ∏ i ∈ I, 2^(i+1)) ≠
      ∑ I ∈ t.powerset, (3 : ℕ).ascFactorial I.card * ∏ i ∈ I, 2^(i+1)

def H2 : Prop :=
  ∀ s t : Finset ℕ, Odd s.card → Odd t.card →
    (∃ i ∈ t, i+1 ∈ t) →
    (∃ r : ℕ, 1 ≤ r ∧ ∀ i ∈ t, r ≤ i ∧ i ≤ 2*r) →
    (∃ i : ℕ, i ∈ t ∧ i+2 ∈ t ∧ i+1 ∉ t) →
    (∑ I ∈ s.powerset, I.card.factorial * ∏ i ∈ I, 2^(i+1)) ≠
      ∑ I ∈ t.powerset, (3 : ℕ).ascFactorial I.card * ∏ i ∈ I, 2^(i+1)

theorem separated_catalog_family (s t : Finset Nat) (r : Nat) (positive : 1 ≤ r)
    (window : ∀ i ∈ t, r ≤ i ∧ i ≤ 2*r)
    (filled : ∀ i, i ∈ t → i+2 ∈ t → i+1 ∈ t)
    (odd : Odd t.card) (nontrivial : 3 ≤ t.card) :
    (∑ I ∈ s.powerset, I.card.factorial * ∏ i ∈ I, 2^(i+1)) ≠
      ∑ I ∈ t.powerset, (3 : Nat).ascFactorial I.card * ∏ i ∈ I, 2^(i+1) := by
  let rec elementary : List Nat → Nat → Nat
    | [], 0 => 1
    | [], _+1 => 0
    | _::xs, 0 => elementary xs 0
    | x::xs, k+1 => elementary xs (k+1) + x * elementary xs k
  
  have constant (xs : List Nat) : elementary xs 0=1 := by
    induction xs with
    | nil => rfl
    | cons x xs ih => exact ih
  
  have past (xs : List Nat) (k : Nat) (h : xs.length<k) : elementary xs k=0 := by
    induction xs generalizing k with
    | nil => cases k with | zero => simp at h | succ k => rfl
    | cons x xs ih =>
      cases k with
      | zero => simp at h
      | succ k =>
        have hk : xs.length<k := by simp at h;omega
        simp [elementary,ih k hk,ih (k+1) (by omega)]
  
  have top (xs : List Nat) : elementary xs xs.length=xs.prod := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [elementary,past xs (xs.length+1) (by omega),ih]
  
  have adjacent (M : Nat) (xs : List Nat) (bound : ∀ a ∈ xs, M≤a) (k : Nat)
      (room : k<xs.length) : M*elementary xs k ≤ (k+1)*elementary xs (k+1) := by
    induction xs generalizing k with
    | nil => simp at room
    | cons x xs ih =>
      have hx := bound x (by simp)
      have tail : ∀ a ∈ xs,M≤a := fun a h => bound a (List.mem_cons_of_mem _ h)
      cases k with
      | zero =>
        simp [constant,elementary]
        omega
      | succ k =>
        have prev := ih tail k (by simp at room;omega)
        have first := Nat.mul_le_mul_right (elementary xs (k+1)) hx
        have second := Nat.mul_le_mul_left x prev
        have pair := Nat.add_le_add first second
        calc
          M*elementary (x::xs) (k+1) ≤ (k+1+1)*(x*elementary xs (k+1)) := by
            simpa only [elementary,Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one,
              Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using pair
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  
  let rec rising (d : Nat) : Nat → Nat
    | 0 => 1
    | k+1 => rising d k * (d+k)
  
  let term (d : Nat) (xs : List Nat) (k : Nat) := rising d k * elementary xs k
  
  have nextTerm (d M : Nat) (hd : 0<d) (xs : List Nat) (h : ∀ a ∈ xs,M≤a) (k : Nat)
      (hk : k<xs.length) : M*term d xs k ≤ term d xs (k+1) := by
    have a := adjacent M xs h k hk
    have b := Nat.mul_le_mul_right (elementary xs (k+1)) (show k+1≤d+k by omega)
    have c := Nat.mul_le_mul_left (rising d k) (Nat.le_trans a b)
    simpa only [term,rising,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using c
  
  let rec prefixSum (f : Nat → Nat) : Nat → Nat
    | 0 => f 0
    | k+1 => prefixSum f k + f (k+1)
  
  have geometric (f : Nat → Nat) (M : Nat) (hM : 0<M) (h0 : 0<f 0) (s : Nat)
      (h : ∀ k,s>k → M*f k ≤ f (k+1)) : (M-1)*prefixSum f s < M*f s := by
    induction s with
    | zero => exact (Nat.mul_lt_mul_right h0).2 (by omega)
    | succ s ih =>
      have e := ih (fun k hk => h k (by omega))
      have step := h s (by omega)
      have strict := Nat.add_lt_add_right (Nat.lt_of_lt_of_le e step) ((M-1)*f (s+1))
      have eq : f (s+1)+(M-1)*f (s+1)=M*f (s+1) := by
        have eq := Nat.add_mul 1 (M-1) (f (s+1))
        rw [Nat.one_mul,show 1+(M-1)=M by omega] at eq
        exact eq.symm
      rw [eq] at strict
      simpa only [prefixSum,Nat.mul_add] using strict
  
  have leadingBound (d M : Nat) (hd : 0<d) (hM : 0<M) (xs : List Nat)
      (h : ∀ a ∈ xs,M≤a) :
      (M-1)*prefixSum (term d xs) xs.length < M*(rising d xs.length * xs.prod) := by
    have g := geometric (term d xs) M hM (by simp [term,rising,constant]) xs.length (nextTerm d M hd xs h)
    simpa only [term,top] using g
  
  have rising_shift (d k : Nat) : rising d (k+1) = d*rising (d+1) k := by
    induction k with
    | zero => simp [rising]
    | succ k ih =>
      change rising d (k+1)*(d+(k+1))=d*(rising (d+1) k*(d+1+k))
      rw [ih,show d+(k+1)=d+1+k by omega,Nat.mul_assoc]
  
  have insertTerm (d x k : Nat) (xs : List Nat) : term d (x::xs) (k+1) =
      term d xs (k+1) + (d*x)*term (d+1) xs k := by
    unfold term
    rw [elementary,Nat.mul_add,rising_shift]
    ac_rfl
  
  have insertPrefix (d x : Nat) (xs : List Nat) (n : Nat) :
      prefixSum (term d (x::xs)) (n+1) = prefixSum (term d xs) (n+1) +
        (d*x)*prefixSum (term (d+1) xs) n := by
    induction n with
    | zero =>
      change term d (x::xs) 0 + term d (x::xs) (0+1) =
        (term d xs 0 + term d xs (0+1)) + d*x*term (d+1) xs 0
      rw [insertTerm]
      simp only [term,rising,constant,Nat.mul_one,Nat.add_assoc]
    | succ n ih =>
      change prefixSum (term d (x::xs)) (n+1) + term d (x::xs) (n+1+1) = _
      rw [ih,insertTerm]
      simp only [prefixSum,Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  
  /- Each element is omitted or included, with the ascending factorial accounting
  for its possible positions among the chosen elements. -/
  let rec moment (d : Nat) : List Nat → Nat
    | [] => 1
    | x::xs => moment d xs + d*x*moment (d+1) xs
  
  have moment_eq (xs : List Nat) (d : Nat) :
      moment d xs = prefixSum (term d xs) xs.length := by
    induction xs generalizing d with
    | nil => rfl
    | cons x xs ih =>
      rw [moment,ih d,ih (d+1)]
      rw [List.length_cons,insertPrefix]
      simp only [prefixSum,term,past xs (xs.length+1) (by omega),Nat.mul_zero,Nat.add_zero]
  
  have twoSided (d M : Nat) (hd : 0<d) (hM : 0<M) (xs : List Nat)
      (h : ∀ a ∈ xs,M≤a) :
      rising d xs.length * xs.prod ≤ moment d xs ∧
      (M-1)*moment d xs < M*(rising d xs.length * xs.prod) := by
    rw [moment_eq]
    constructor
    · have bound (f : Nat → Nat) (n : Nat) : f n ≤ prefixSum f n := by
        cases n with
        | zero => exact Nat.le_refl _
        | succ k => exact Nat.le_add_left _ _
      simpa only [term,top] using bound (term d xs) xs.length
    · exact leadingBound d M hd hM xs h
  let rec run (s : Nat) : Nat → List Nat
    | 0 => []
    | n+1 => s :: run (s+1) n
  
  let rec image (s : Nat) : Nat → List Nat
    | 0 => []
    | 1 => [s,s+1]
    | n+2 => s :: (run (s+2) n ++ [s+n+3])
  
  let mask (xs : List Nat) := (xs.map (fun e => 2^e)).sum
  
  have mask_nil : mask [] = 0 := rfl
  have mask_cons (s : Nat) (xs : List Nat) :
      mask (s::xs) = 2^s+mask xs := rfl
  have mask_append (xs ys : List Nat) : mask (xs++ys) = mask xs+mask ys := by
    simp [mask,List.sum_append]
  
  have mask_interval (s n : Nat) : mask (run s n) + 2^s = 2^(s+n) := by
    induction n generalizing s with
    | zero => simp [run]
    | succ n ih =>
      have h := ih (s+1)
      rw [show s+1+n=s+(n+1) by omega, Nat.pow_succ 2 s] at h
      rw [run, mask_cons]
      omega
  
  have triple_mask (s n : Nat) : mask (image s n) = 3*mask (run s n) := by
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => simp [image,run,mask,Nat.pow_succ]; omega
      | succ n =>
        have h := mask_interval (s+2) n
        rw [show s+2+n=s+n+2 by omega] at h
        have hs : 2^(s+2)=4*2^s := by rw [Nat.pow_succ,Nat.pow_succ];omega
        rw [hs] at h
        have he : 2^(s+n+3)=2*2^(s+n+2) := by rw [Nat.pow_succ];omega
        simp only [image,run,mask_cons,mask_append,mask_nil,Nat.add_zero]
        rw [show s+1+1=s+2 by omega,he,Nat.pow_succ 2 s]
        omega
  
  have run_length (s n : Nat) : (run s n).length=n := by
    induction n generalizing s with
    | zero => rfl
    | succ n ih => simp [run,ih]
  
  have image_factors (s n : Nat) :
      n ≤ (image s n).length ∧ (run s n).sum+n ≤ (image s n).sum := by
    cases n with
    | zero => simp [image,run]
    | succ n =>
      cases n with
      | zero => simp [run,image,run_length]
      | succ n =>
        simp [run,image,List.sum_append, show s+1+1=s+2 by omega]
        omega
  
  let source (rs : List (Nat × Nat)) := rs.flatMap (fun p => run p.1 p.2)
  let expanded (rs : List (Nat × Nat)) := rs.flatMap (fun p => image p.1 p.2)
  
  have all_runs (rs : List (Nat × Nat)) :
      mask (expanded rs)=3*mask (source rs) ∧
      (source rs).length ≤ (expanded rs).length ∧
      (source rs).sum+(source rs).length ≤ (expanded rs).sum := by
    induction rs with
    | nil => decide
    | cons r t ih =>
      obtain ⟨s,n⟩ := r
      obtain ⟨im,ic,ie⟩ := ih
      obtain ⟨hc,he⟩ := image_factors s n
      have hm := triple_mask s n
      simp only [expanded,source,List.flatMap_cons,mask_append,List.length_append,List.sum_append] at *
      simp only [run_length] at *
      omega
  have mem_run (s n j : Nat) : j ∈ run s n ↔ s≤j ∧ j<s+n := by
    induction n generalizing s with
    | zero => simp [run]
    | succ n ih => simp only [run,List.mem_cons,ih]; omega
  
  have increasing_run (s n : Nat) : (run s n).Pairwise (· < ·) := by
    induction n generalizing s with
    | zero => exact .nil
    | succ n ih =>
      apply List.pairwise_cons.mpr
      exact ⟨fun j hj => ((mem_run _ _ _).mp hj).1, ih _⟩
  
  have image_range (s n j : Nat) (h : j∈image s n) :
      0<n ∧ s≤j ∧ j<s+n+2 := by
    cases n with
    | zero => simp [image] at h
    | succ n =>
      cases n with
      | zero => simp [image] at h; omega
      | succ n =>
        simp only [image,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at h
        rw [mem_run] at h
        omega
  
  have increasing_image (s n : Nat) : (image s n).Pairwise (· < ·) := by
    cases n with
    | zero => exact .nil
    | succ n =>
      cases n with
      | zero => simp [image]
      | succ n =>
        apply List.pairwise_cons.mpr
        constructor
        · intro j hj
          simp only [List.mem_append,List.mem_singleton] at hj
          rw [mem_run] at hj
          omega
        · apply List.pairwise_append.mpr
          refine ⟨increasing_run _ _,by simp,?_⟩
          intro i hi j hj
          obtain ⟨_,hu⟩ := (mem_run _ _ _).mp hi
          have : j=s+n+3 := by simpa using hj
          omega
  
  let Separated (rs : List (Nat × Nat)) : Prop :=
    rs.Pairwise (fun p q => p.1+p.2+2≤q.1)
  
  have build_increasing (rs : List (Nat × Nat)) (sep : Separated rs)
      (F : Nat → Nat → List Nat)
      (inc : ∀ s n, (F s n).Pairwise (· < ·))
      (bound : ∀ s n j, j∈F s n → s≤j ∧ j<s+n+2) :
      (rs.flatMap (fun p => F p.1 p.2)).Pairwise (· < ·) := by
    induction rs with
    | nil => exact .nil
    | cons p ps ih =>
      obtain ⟨first,tail⟩ := List.pairwise_cons.mp sep
      apply List.pairwise_append.mpr
      refine ⟨inc _ _,ih tail,?_⟩
      intro i hi j hj
      obtain ⟨q,hq,hj⟩ := List.mem_flatMap.mp hj
      have := first q hq
      have := (bound _ _ j hj).1
      have := (bound _ _ i hi).2
      omega
  
  have source_sorted {rs} (sep : Separated rs) : (source rs).Pairwise (· < ·) := by
    exact build_increasing rs sep run increasing_run (fun s n j h => by
      obtain ⟨u,v⟩ := (mem_run _ _ _).mp h
      omega)
  
  have expanded_sorted {rs} (sep : Separated rs) : (expanded rs).Pairwise (· < ·) := by
    exact build_increasing rs sep image increasing_image (fun _ _ _ h => (image_range _ _ _ h).2)
  
  have expanded_within {rs : List (Nat × Nat)} {R : Nat} (hi : ∀ j∈source rs,j<2*R) :
      ∀ j∈expanded rs, j<2*R+2 := by
    intro j hj
    obtain ⟨⟨s,n⟩,hp,hj⟩ := List.mem_flatMap.mp hj
    obtain ⟨npos,_,ju⟩ := image_range s n j hj
    have hx : s+n-1∈source rs := by
      apply List.mem_flatMap.mpr
      exact ⟨(s,n),hp,(mem_run _ _ _).mpr (by omega)⟩
    have := hi _ hx
    omega
  have modulus_dvd_mask (S : List Nat) (k : Nat) (h : ∀ j ∈ S, k≤j) :
      2^k ∣ mask S := by
    induction S with
    | nil => simp [mask]
    | cons x xs ih =>
      rw [mask_cons]
      apply Nat.dvd_add
      · exact Nat.pow_dvd_pow 2 (h x (by simp))
      · exact ih (fun j hj => h j (by simp [hj]))
  
  /- In a strictly increasing list of exponents every summand gives precisely one set bit. -/
  have testBit_mask_iff (S : List Nat) (hs : S.Pairwise (· < ·)) (i : Nat) :
      (mask S).testBit i = true ↔ i ∈ S := by
    induction S with
    | nil => simp [mask]
    | cons e tail ih =>
      obtain ⟨hlt,ho⟩ := List.pairwise_cons.mp hs
      obtain ⟨a,ha⟩ := modulus_dvd_mask tail (e+1) (fun j hj => hlt j hj)
      have hsmall : 2^e < 2^(e+1) := by
        rw [Nat.pow_succ]
        have := Nat.two_pow_pos e
        omega
      have join : mask (e::tail) = mask tail ||| 2^e := by
        rw [mask_cons,ha,Nat.add_comm]
        exact Nat.two_pow_add_eq_or_of_lt hsmall a
      rw [join,Nat.testBit_or,Nat.testBit_two_pow]
      simp only [Bool.or_eq_true, decide_eq_true_eq, ih ho, List.mem_cons]
      grind
  
  have prefix_subset (P S : List Nat) (hp : P.Pairwise (· < ·)) (hs : S.Pairwise (· < ·))
      (k : Nat) (hmod : mask P % 2^k = mask S % 2^k) (hw : ∀ i ∈ P, i<k) :
      ∀ i ∈ P, i ∈ S := by
    intro i hi
    apply (testBit_mask_iff S hs i).mp
    have h := congrArg (fun n : Nat => n.testBit i) hmod
    simpa [Nat.testBit_mod_two_pow,hw i hi,(testBit_mask_iff P hp i).mpr hi] using h.symm
  
  have sorted_sublist_of_subset (P S : List Nat) (hp : P.Pairwise (· < ·)) (hs : S.Pairwise (· < ·))
      (hi : ∀ i ∈ P, i ∈ S) : P.Sublist S := by
    induction S generalizing P with
    | nil =>
      cases P with
      | nil => exact .slnil
      | cons p ps => exact (by simpa using hi p (by simp) : False).elim
    | cons s ss ih =>
      obtain ⟨hs₁,hs₂⟩ := List.pairwise_cons.mp hs
      cases P with
      | nil => simp [mask]
      | cons p ps =>
        obtain ⟨hp₁,hp₂⟩ := List.pairwise_cons.mp hp
        by_cases hps : p=s
        · subst s
          apply List.Sublist.cons_cons
          apply ih ps hp₂ hs₂
          intro i him
          have h := List.mem_cons.mp (hi i (by simp [him]))
          have := hp₁ i him
          rcases h with h | h
          · omega
          · exact h
        · apply List.Sublist.cons
          apply ih (p::ps) (List.pairwise_cons.mpr ⟨hp₁,hp₂⟩) hs₂
          intro i him
          have h := List.mem_cons.mp (hi i him)
          rcases h with h | h
          · subst i
            have hh := List.mem_cons.mp (hi p (by simp))
            obtain hh | hh := hh
            · contradiction
            · have := hs₁ p hh
              rcases List.mem_cons.mp him with h | h
              · omega
              · have := hp₁ s h
                omega
          · exact h
  
  have sublist_sum {P S : List Nat} (h : P.Sublist S) : P.sum≤S.sum := by
    induction h with
    | slnil => exact Nat.le_refl _
    | cons x _ ih => simp only [List.sum_cons];omega
    | cons_cons x _ ih => simp only [List.sum_cons];omega
  /- The augmentation above the empty subset is divisible by d times the shared dyadic weight. -/
  have first_order (d M : Nat) (xs : List Nat) (h : ∀ x ∈ xs, M ∣ x) :
      ∃ n, moment d xs = 1 + d*M*n := by
    induction xs with
    | nil => exact ⟨0,by simp [moment]⟩
    | cons x xs ih =>
      obtain ⟨a,rfl⟩ := h x (by simp)
      obtain ⟨v,hv⟩ := ih (fun y hy => h y (by simp [hy]))
      refine ⟨v+a*moment (d+1) xs,?_⟩
      rw [moment,hv]
      grind
  
  /- Distinct powers of two have at most one weight outside the doubled common divisor.
  For odd d this gives two further binary digits beyond the plain quadratic estimate. -/
  have quadratic_remainder (d M : Nat) (xs : List Nat)
      (he : ∃ b, d+1=2*b)
      (h : ∀ x ∈ xs, M ∣ x)
      (hp : xs.Pairwise (fun _ y => 2*M ∣ y)) :
      ∃ n, moment d xs = 1+d*xs.sum+(4*M*M)*n := by
    induction xs with
    | nil => exact ⟨0,by simp [moment]⟩
    | cons x xs ih =>
      obtain ⟨a,rfl⟩ := h x (by simp)
      obtain ⟨v,hv⟩ := ih (fun y hy => h y (by simp [hy])) (List.pairwise_cons.mp hp).2
      obtain ⟨w,hw⟩ := first_order (d+1) (2*M) xs (List.pairwise_cons.mp hp).1
      obtain ⟨b,hb⟩ := he
      refine ⟨v+d*a*b*w,?_⟩
      rw [moment,hv,hw,hb,List.sum_cons]
      grind
  have rising3 (m : Nat) : 2*rising 3 m = (m+1)*(m+2)*rising 1 m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [rising]
      rw [← Nat.mul_assoc,ih]
      have ha : 3+m=m+1+2 := by omega
      have hb : 1+m=m+1 := by omega
      rw [ha,hb]
      ac_rfl
  
  have factorial_le {m n : Nat} (h : m≤n) : rising 1 m ≤ rising 1 n := by
    induction h with
    | refl => exact Nat.le_refl _
    | step h ih =>
      apply Nat.le_trans ih
      simpa only [rising,Nat.mul_one] using Nat.mul_le_mul_left (rising 1 _) (show 1≤1+_ by omega)
  
  have exponential_gap (m : Nat) (hm : 5≤m) : 2*(m+1)*(m+2)≤3*2^m := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      by_cases he : m=5
      · subst m; decide
      · have hs : 5≤m-1 := by omega
        have ha := ih (m-1) (by omega) hs
        have h₁ : (m-1)+1=m := by omega
        have h₂ : (m-1)+2=m+1 := by omega
        rw [h₁,h₂] at ha
        have h₃ := Nat.mul_le_mul_right 2 ha
        have h₄ := Nat.mul_le_mul_left (2*(m+1)) (show m+2≤m*2 by omega)
        have he : 2*(m+1)*(m*2) = 2*m*(m+1)*2 := by ac_rfl
        rw [he] at h₄
        have hp : 2^m=2^(m-1)*2 := by
          conv => lhs; rw [← h₁,Nat.pow_succ]
        rw [hp,← Nat.mul_assoc 3]
        exact Nat.le_trans h₄ h₃
  
  /- Comparison for arbitrary supports whose dyadic mask forces at least the indicated product. -/
  have no_equal_moments (S T : List Nat)
      (h4 : ∀ x ∈ T, 4≤x) (hm : 5≤T.length) (hc : T.length≤S.length)
      (hp : 2^T.length*T.prod≤S.prod) :
      moment 3 T < moment 1 S := by
    obtain ⟨_,higher⟩ := twoSided 3 4 (by decide) (by decide) T h4
    have lower : rising 1 S.length*S.prod ≤ moment 1 S := by
      rw [moment_eq]
      have bound (f : Nat → Nat) (n : Nat) : f n ≤ prefixSum f n := by
        cases n with
        | zero => exact Nat.le_refl _
        | succ k => exact Nat.le_add_left _ _
      simpa [term,top] using bound (term 1 S) S.length
    have num := exponential_gap T.length hm
    have scaled := Nat.mul_le_mul_right (rising 1 T.length*T.prod) num
    have htop : 4*(rising 3 T.length*T.prod) =
        (2*(T.length+1)*(T.length+2))*(rising 1 T.length*T.prod) := by
      calc
        _ = 2*(2*rising 3 T.length)*T.prod := by rw [show 4=2*2 by decide];ac_rfl
        _ = _ := by rw [rising3];ac_rfl
    rw [← htop] at scaled
    have size := Nat.mul_le_mul (factorial_le hc) hp
    have swap : (3*2^T.length)*(rising 1 T.length*T.prod) =
        3*(rising 1 T.length*(2^T.length*T.prod)) := by ac_rfl
    rw [swap] at scaled
    have capping := Nat.mul_le_mul_left 3 (Nat.le_trans size lower)
    have hlt := Nat.lt_of_lt_of_le higher (Nat.le_trans scaled capping)
    omega
  let weights (S : List Nat) := S.map (fun j => 2^j)
  
  have weights_prod (S : List Nat) : (weights S).prod=2^S.sum := by
    induction S with
    | nil => rfl
    | cons x xs ih => simpa [weights,List.sum_cons,Nat.pow_add] using congrArg (fun a => 2^x*a) ih
  
  have div_weights (S : List Nat) (R : Nat) (hr : ∀ i∈S,R≤i) :
      ∀ x∈weights S,2^R ∣ x := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact Nat.pow_dvd_pow 2 (hr i hi)
  
  have pair_weights (S : List Nat) (R : Nat) (hs : S.Pairwise (· < ·))
      (hr : ∀ i∈S,R≤i) : (weights S).Pairwise (fun _ y => 2*2^R ∣ y) := by
    apply List.pairwise_map.mpr
    induction S with
    | nil => exact .nil
    | cons e tail ih =>
      obtain ⟨first,more⟩ := List.pairwise_cons.mp hs
      apply List.pairwise_cons.mpr
      constructor
      · intro j hj
        have := first j hj
        have := hr e (by simp)
        have hp := Nat.pow_dvd_pow 2 (show R+1≤j by omega)
        simpa only [Nat.pow_succ,Nat.mul_comm] using hp
      · exact ih more (fun j hj => hr j (by simp [hj]))
  
  have precision (d R : Nat) (S : List Nat) (he : ∃ b,d+1=2*b)
      (hs : S.Pairwise (· < ·)) (hr : ∀ i∈S,R≤i) :
      ∃ a, moment d (weights S) = 1+d*mask S+2^(2*R+2)*a := by
    have e : 4*2^R*2^R=2^(2*R+2) := by
      rw [show 2*R+2=2+R+R by omega,Nat.pow_add,Nat.pow_add]
    exact e ▸ quadratic_remainder d (2^R) (weights S) he (div_weights S R hr)
      (pair_weights S R hs hr)
  
  have ordinary_in_range (S T : List Nat) (R : Nat) (hs : S.Pairwise (· < ·))
      (hr : ∀ i∈T,R≤i) (equal : moment 1 (weights S) = moment 3 (weights T)) :
      ∀ i∈S,R≤i := by
    cases S with
    | nil => simp [mask]
    | cons e tail =>
      obtain ⟨up, _⟩ := List.pairwise_cons.mp hs
      have low : R≤e := by
        apply Nat.le_of_not_gt
        intro he
        have hr' : ∀ i∈T,e+1≤i := fun i hi => Nat.le_trans he (hr i hi)
        obtain ⟨a,ha⟩ := first_order 3 (2^(e+1)) (weights T) (div_weights T (e+1) hr')
        obtain ⟨b,hb⟩ := first_order 1 (2^(e+1)) (weights tail) (div_weights tail (e+1) up)
        obtain ⟨c,hc⟩ := first_order 2 1 (weights tail) (by simp)
        change moment 1 (weights tail) + 1*2^e*moment 2 (weights tail) = _ at equal
        rw [hb,hc,ha,Nat.pow_succ] at equal
        have scale : 2^e * (2*b+1+2*c) = 2^e * (6*a) := by grind
        have h := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos e) scale
        omega
      intro i hi
      rcases List.mem_cons.mp hi with rfl | ht
      · exact low
      · have := up i ht
        omega
  
  /- Arbitrarily many arbitrarily long runs, with two or more absent indices between runs.
  The ordinary support is unrestricted in both length and largest exponent. -/
  have separated_no_collision (rs : List (Nat × Nat)) (S : List Nat) (R : Nat)
      (sep : Separated rs) (hs : S.Pairwise (· < ·)) (hr2 : 2≤R)
      (hr : ∀ j∈source rs,R≤j ∧ j<2*R) (hm : 5≤(source rs).length) :
      moment 1 (weights S) ≠ moment 3 (weights (source rs)) := by
    intro equal
    have ht := source_sorted sep
    have hT := fun i hi => (hr i hi).1
    have hS := ordinary_in_range S (source rs) R hs hT equal
    obtain ⟨a,ha⟩ := precision 1 R S ⟨1,rfl⟩ hs hS
    obtain ⟨b,hb⟩ := precision 3 R (source rs) ⟨2,rfl⟩ ht hT
    have sumEq : mask S+2^(2*R+2)*a=3*mask (source rs)+2^(2*R+2)*b := by omega
    have reduced := congrArg (fun n => n % 2^(2*R+2)) sumEq
    simp only [Nat.add_mul_mod_self_left] at reduced
    obtain ⟨hmasks,hlen,hexp⟩ := all_runs rs
    rw [←hmasks] at reduced
    have subset := prefix_subset (expanded rs) S (expanded_sorted sep) hs (2*R+2) reduced.symm
      (expanded_within (fun j hj => (hr j hj).2))
    have sublist := sorted_sublist_of_subset (expanded rs) S (expanded_sorted sep) hs subset
    have card := Nat.le_trans hlen sublist.length_le
    have sum := Nat.le_trans hexp (sublist_sum sublist)
    have product : 2^(weights (source rs)).length*(weights (source rs)).prod ≤ (weights S).prod := by
      rw [weights_prod,weights_prod,←Nat.pow_add]
      simpa [weights,Nat.add_comm] using Nat.pow_le_pow_right (by decide : 0<2) sum
    have h4 : ∀ x∈weights (source rs),4≤x := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      exact Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_trans hr2 (hT j hj))
    have gt := no_equal_moments _ _ h4 (by simpa [weights] using hm)
      (by simpa [weights] using card) product
    omega
  /- Every nonempty run contributes its first exponent to the source. -/
  have start_mem_source (rs : List (Nat × Nat))
      (positive : ∀ p ∈ rs, 0 < p.2) {p : Nat × Nat} (hp : p ∈ rs) :
      p.1 ∈ source rs := by
    apply List.mem_flatMap.mpr
    refine ⟨p, hp, (mem_run _ _ _).mpr ?_⟩
    have := positive p hp
    exact ⟨Nat.le_refl _, by omega⟩
  
  /- A strictly increasing finite support without a single missing exponent
  between two present exponents is a union of separated runs. -/
  have exists_separated_runs (xs : List Nat) (sorted : xs.Pairwise (· < ·))
      (filled : ∀ i, i ∈ xs → i+2 ∈ xs → i+1 ∈ xs) :
      ∃ rs : List (Nat × Nat), Separated rs ∧
        (∀ p ∈ rs, 0 < p.2) ∧ source rs = xs := by
    induction xs with
    | nil =>
      exact ⟨[], by simp [Separated], by simp, rfl⟩
    | cons x xs ih =>
      obtain ⟨first, sortedTail⟩ := List.pairwise_cons.mp sorted
      have filledTail : ∀ i, i ∈ xs → i+2 ∈ xs → i+1 ∈ xs := by
        intro i hi hj
        have h := filled i (List.mem_cons_of_mem _ hi) (List.mem_cons_of_mem _ hj)
        rcases List.mem_cons.mp h with e | h
        · have := first i hi
          omega
        · exact h
      obtain ⟨rs, separated, positive, sourceEq⟩ := ih sortedTail filledTail
      cases rs with
      | nil =>
        have empty : xs = [] := sourceEq.symm
        subst xs
        refine ⟨[(x, 1)], by simp [Separated], ?_, ?_⟩
        · simp
        · rfl
      | cons p rest =>
        obtain ⟨y, n⟩ := p
        have hn : 0 < n := positive (y, n) (by simp)
        cases n with
        | zero => omega
        | succ n =>
          have sourceEq' : y :: (run (y+1) n ++ source rest) = xs := sourceEq
          have hy : y ∈ xs := by rw [← sourceEq']; simp
          have hxy : x < y := first y hy
          have headSorted : (y :: (run (y+1) n ++ source rest)).Pairwise (· < ·) := by
            simpa only [sourceEq'] using sortedTail
          have headLower : ∀ j ∈ xs, y ≤ j := by
            intro j hj
            rw [← sourceEq'] at hj
            rcases List.mem_cons.mp hj with e | hj
            · omega
            · exact Nat.le_of_lt ((List.pairwise_cons.mp headSorted).1 j hj)
          obtain ⟨firstRun, restSeparated⟩ := List.pairwise_cons.mp separated
          by_cases adjacent : x+1 = y
          · refine ⟨(x, n+2) :: rest, ?_, ?_, ?_⟩
            · apply List.pairwise_cons.mpr
              refine ⟨?_, restSeparated⟩
              intro q hq
              have bound := firstRun q hq
              change y+(n+1)+2 ≤ q.1 at bound
              change x+(n+2)+2 ≤ q.1
              omega
            · intro q hq
              rcases List.mem_cons.mp hq with rfl | hq
              · simp
              · exact positive q (List.mem_cons_of_mem _ hq)
            · change x :: (run (x+1) (n+1) ++ source rest) = x :: xs
              rw [adjacent]
              exact congrArg (List.cons x) sourceEq'
          · have gap : x+3 ≤ y := by
              by_contra small
              have e : y = x+2 := by omega
              have between := filled x (by simp)
                (List.mem_cons_of_mem _ (e ▸ hy))
              rcases List.mem_cons.mp between with e' | between
              · omega
              · have := headLower (x+1) between
                omega
            refine ⟨(x, 1) :: (y, n+1) :: rest, ?_, ?_, ?_⟩
            · apply List.pairwise_cons.mpr
              refine ⟨?_, separated⟩
              intro q hq
              have hqSource := start_mem_source ((y, n+1) :: rest) positive hq
              have hqTail : q.1 ∈ xs := sourceEq ▸ hqSource
              have := headLower q.1 hqTail
              change x+1+2 ≤ q.1
              omega
            · intro q hq
              rcases List.mem_cons.mp hq with rfl | hq
              · simp
              · exact positive q hq
            · change x :: source ((y, n+1) :: rest) = x :: xs
              exact congrArg (List.cons x) sourceEq
  
  have image_length_at_least_two (a n : Nat) (positive : 0 < n) :
      2 ≤ (image a n).length := by
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero => simp [image]
      | succ n => simp [image, run_length]
  
  /- Three source bits and at most three expanded bits force one length-three run. -/
  have three_runs_single (rs : List (Nat × Nat))
      (positive : ∀ p ∈ rs, 0 < p.2)
      (three : (source rs).length = 3) (small : (expanded rs).length ≤ 3) :
      ∃ a, rs = [(a, 3)] := by
    cases rs with
    | nil => simp [source] at three
    | cons p rest =>
      cases rest with
      | nil =>
        obtain ⟨a, n⟩ := p
        have hn : n = 3 := by simpa [source, run_length] using three
        subst n
        exact ⟨a, rfl⟩
      | cons q rest =>
        have hp := image_length_at_least_two p.1 p.2 (positive p (by simp))
        have hq := image_length_at_least_two q.1 q.2 (positive q (by simp))
        simp only [expanded, List.flatMap_cons, List.length_append] at small
        omega
  
  have sublist_eq_of_equal_length {xs ys : List Nat} (sub : xs.Sublist ys)
      (same : xs.length = ys.length) : xs = ys := by
    revert same
    induction sub with
    | slnil =>
      intro _
      rfl
    | cons x sub ih =>
      intro same
      have := sub.length_le
      simp only [List.length_cons] at same
      omega
    | cons_cons x sub ih =>
      intro same
      exact congrArg (List.cons x) (ih (Nat.succ.inj same))
  
  /- The two forced triples have the same constant, linear and quadratic terms. -/
  have three_run_difference (a : Nat) :
      moment 1 (weights (expanded [(a, 3)])) + 96 * (2^a)^3 =
        moment 3 (weights (source [(a, 3)])) := by
    simp [expanded, source, weights, image, run, moment, Nat.pow_add]
    ring
  
  have three_larger_support (S T : List Nat) (three : T.length = 3)
      (atLeastFour : 4 ≤ S.length) (ordinaryPositive : ∀ x ∈ S, 1 ≤ x)
      (exceptionalLarge : ∀ x ∈ T, 4 ≤ x) (product : 8*T.prod ≤ S.prod) :
      moment 3 T < moment 1 S := by
    have lower := (twoSided 1 1 (by decide) (by decide) S ordinaryPositive).1
    have upper := (twoSided 3 4 (by decide) (by decide) T exceptionalLarge).2
    have factorial : 24 ≤ rising 1 S.length := by
      simpa [rising] using
        (factorial_le atLeastFour : rising 1 4 ≤ _)
    have scaled := Nat.le_trans (Nat.mul_le_mul factorial product) lower
    simp only [three, rising] at upper
    omega
  
  /- The three-element case admits every possible ordinary support. -/
  have separated_three_no_collision (rs : List (Nat × Nat)) (S : List Nat) (R : Nat)
      (sep : Separated rs) (positive : ∀ p ∈ rs, 0 < p.2)
      (hs : S.Pairwise (· < ·)) (hr2 : 2 ≤ R)
      (hr : ∀ j ∈ source rs, R ≤ j ∧ j < 2*R)
      (three : (source rs).length = 3) :
      moment 1 (weights S) ≠ moment 3 (weights (source rs)) := by
    intro equal
    have ht := source_sorted sep
    have hT := fun i hi => (hr i hi).1
    have hS := ordinary_in_range S (source rs) R hs hT equal
    obtain ⟨a, ha⟩ := precision 1 R S ⟨1, rfl⟩ hs hS
    obtain ⟨b, hb⟩ := precision 3 R (source rs) ⟨2, rfl⟩ ht hT
    have sumEq : mask S + 2^(2*R+2)*a =
        3*mask (source rs) + 2^(2*R+2)*b := by omega
    have reduced := congrArg (fun n => n % 2^(2*R+2)) sumEq
    simp only [Nat.add_mul_mod_self_left] at reduced
    obtain ⟨hmasks, hlen, hexp⟩ := all_runs rs
    rw [← hmasks] at reduced
    have subset := prefix_subset (expanded rs) S (expanded_sorted sep) hs (2*R+2)
      reduced.symm (expanded_within (fun j hj => (hr j hj).2))
    have sublist := sorted_sublist_of_subset (expanded rs) S (expanded_sorted sep) hs subset
    have card := Nat.le_trans hlen sublist.length_le
    have sum := Nat.le_trans hexp (sublist_sum sublist)
    have product : 8 * (weights (source rs)).prod ≤ (weights S).prod := by
      rw [weights_prod, weights_prod, show 8 = 2^3 by decide, ← Nat.pow_add]
      have powers := Nat.pow_le_pow_right (by decide : 0 < 2) sum
      simpa only [three, Nat.add_comm] using powers
    have h4 : ∀ x ∈ weights (source rs), 4 ≤ x := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_trans hr2 (hT j hj))
    by_cases large : 4 ≤ S.length
    · have h1 : ∀ x ∈ weights S, 1 ≤ x := by
        intro x hx
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
        exact Nat.two_pow_pos j
      have stronger := three_larger_support (weights S) (weights (source rs))
        (by simpa [weights] using three) (by simpa [weights] using large) h1 h4 product
      omega
    · have sameSize : S.length = 3 := by omega
      have expandedSmall : (expanded rs).length ≤ 3 := by omega
      obtain ⟨c, rfl⟩ := three_runs_single rs positive three expandedSmall
      have exactSupport : expanded [(c, 3)] = S :=
        sublist_eq_of_equal_length sublist (by omega)
      rw [← exactSupport] at equal
      have difference := three_run_difference c
      have positiveDifference : 0 < 96 * (2^c)^3 := by positivity
      omega
  
  have strict_of_nodup (xs : List Nat) (ordered : xs.Pairwise (· ≤ ·))
      (distinct : xs.Nodup) : xs.Pairwise (· < ·) := by
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      obtain ⟨first, tail⟩ := List.pairwise_cons.mp ordered
      obtain ⟨absent, distinctTail⟩ := List.nodup_cons.mp distinct
      apply List.pairwise_cons.mpr
      refine ⟨?_, ih tail distinctTail⟩
      intro y hy
      have lower := first y hy
      have different : x ≠ y := by
        intro e
        subst y
        exact absent hy
      omega
  
  /- The actual catalog sum obeys the same insertion rule as the list moment. -/
  have powerset_insert {P : Finset Nat} {a : Nat} (ha : a ∉ P) (b : Nat) :
      (∑ I ∈ (insert a P).powerset, b.ascFactorial I.card * ∏ i ∈ I, 2^(i+1)) =
        (∑ I ∈ P.powerset, b.ascFactorial I.card * ∏ i ∈ I, 2^(i+1)) +
        b * 2^(a+1) *
          (∑ I ∈ P.powerset, (b+1).ascFactorial I.card * ∏ i ∈ I, 2^(i+1)) := by
    rw [Finset.sum_powerset_insert ha]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro I hI
    have hi : a ∉ I := fun h => ha (Finset.mem_powerset.mp hI h)
    rw [Finset.card_insert_of_notMem hi, Finset.prod_insert hi,
      Nat.ascFactorial_succ, ← Nat.succ_ascFactorial]
    ring
  
  have powerset_eq_moment (xs : List Nat) (b : Nat) (distinct : xs.Nodup) :
      (∑ I ∈ xs.toFinset.powerset, b.ascFactorial I.card * ∏ i ∈ I, 2^(i+1)) =
        moment b (weights (xs.map (fun i => i+1))) := by
    induction xs generalizing b with
    | nil => simp [weights, moment]
    | cons a xs ih =>
      obtain ⟨absent, distinctTail⟩ := List.nodup_cons.mp distinct
      have ha : a ∉ xs.toFinset := by simpa using absent
      rw [List.toFinset_cons, powerset_insert ha]
      change _ = moment b (weights (xs.map (fun i => i+1))) +
        b * 2^(a+1) * moment (b+1) (weights (xs.map (fun i => i+1)))
      rw [ih b distinctTail, ih (b+1) distinctTail]
  
  /- The ordinary support has no size, height or parity restriction. The odd
  exceptional support may contain arbitrarily many arbitrarily long runs. -/
  have catalog_separated_family (s t : Finset Nat) (r : Nat) (positive : 1 ≤ r)
      (window : ∀ i ∈ t, r ≤ i ∧ i ≤ 2*r)
      (filled : ∀ i, i ∈ t → i+2 ∈ t → i+1 ∈ t)
      (odd : Odd t.card) (nontrivial : 3 ≤ t.card) :
      (∑ I ∈ s.powerset, I.card.factorial * ∏ i ∈ I, 2^(i+1)) ≠
        ∑ I ∈ t.powerset, (3 : Nat).ascFactorial I.card * ∏ i ∈ I, 2^(i+1) := by
    have sorted (u : Finset Nat) : (u.sort (· ≤ ·)).Pairwise (· < ·) :=
      strict_of_nodup _ (u.pairwise_sort (· ≤ ·)) (u.sort_nodup (· ≤ ·))
    have shiftedSorted (u : Finset Nat) :
        ((u.sort (· ≤ ·)).map (fun i => i+1)).Pairwise (· < ·) := by
      apply List.pairwise_map.mpr
      exact (sorted u).imp (by intro a b h; omega)
    have shiftedFilled : ∀ j, j ∈ (t.sort (· ≤ ·)).map (fun i => i+1) →
        j+2 ∈ (t.sort (· ≤ ·)).map (fun i => i+1) →
        j+1 ∈ (t.sort (· ≤ ·)).map (fun i => i+1) := by
      intro j hj hk
      obtain ⟨a, ha, ea⟩ := List.mem_map.mp hj
      obtain ⟨b, hb, eb⟩ := List.mem_map.mp hk
      have hab : b = a+2 := by omega
      have ha' : a ∈ t := (Finset.mem_sort (· ≤ ·)).mp ha
      have hb' : a+2 ∈ t := by
        simpa only [hab] using (Finset.mem_sort (· ≤ ·)).mp hb
      have middle := filled a ha' hb'
      apply List.mem_map.mpr
      exact ⟨a+1, (Finset.mem_sort (· ≤ ·)).mpr middle, by omega⟩
    obtain ⟨rs, separated, positiveRuns, sourceEq⟩ :=
      exists_separated_runs _ (shiftedSorted t) shiftedFilled
    have inWindow : ∀ j ∈ source rs, r+1 ≤ j ∧ j < 2*(r+1) := by
      intro j hj
      rw [sourceEq] at hj
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
      have := window i ((Finset.mem_sort (· ≤ ·)).mp hi)
      omega
    have noCollision : moment 1
        (weights ((s.sort (· ≤ ·)).map (fun i => i+1))) ≠
        moment 3 (weights (source rs)) := by
      by_cases three : t.card = 3
      · apply separated_three_no_collision rs _ (r+1) separated positiveRuns
          (shiftedSorted s) (by omega) inWindow
        simpa only [sourceEq, List.length_map, Finset.length_sort] using three
      · have large : 5 ≤ t.card := by
          obtain ⟨k, hk⟩ := odd
          omega
        apply separated_no_collision rs _ (r+1) separated (shiftedSorted s)
          (by omega) inWindow
        simpa only [sourceEq, List.length_map, Finset.length_sort] using large
    intro collision
    apply noCollision
    rw [sourceEq]
    have ordinary := powerset_eq_moment (s.sort (· ≤ ·)) 1 (s.sort_nodup (· ≤ ·))
    have exceptional := powerset_eq_moment (t.sort (· ≤ ·)) 3 (t.sort_nodup (· ≤ ·))
    simp only [Finset.sort_toFinset, Nat.one_ascFactorial] at ordinary exceptional
    exact ordinary.symm.trans (collision.trans exceptional)
  exact catalog_separated_family s t r positive window filled odd nontrivial

theorem main : H1 → H2 → OMA.R_oeis_a359795_R1_H2_R3.H1 := by
  classical
  intro wide oneGap s t oddS oddT adjacent
  have nontrivial : 3 ≤ t.card := by
    obtain ⟨i, hi, hi1⟩ := adjacent
    have pair : ({i, i+1} : Finset ℕ) ⊆ t := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact hi
      · exact hi1
    have count := Finset.card_le_card pair
    have different : i ≠ i+1 := by omega
    have two : 2 ≤ t.card := by simpa [different] using count
    obtain ⟨k, hk⟩ := oddT
    omega
  by_cases window : ∃ r : ℕ, 1 ≤ r ∧ ∀ i ∈ t, r ≤ i ∧ i ≤ 2*r
  · by_cases gap : ∃ i : ℕ, i ∈ t ∧ i+2 ∈ t ∧ i+1 ∉ t
    · exact oneGap s t oddS oddT adjacent window gap
    · obtain ⟨r, positive, bounds⟩ := window
      apply separated_catalog_family s t r positive bounds ?_ oddT nontrivial
      intro i hi hi2
      by_contra absent
      exact gap ⟨i, hi, hi2, absent⟩
  · exact wide s t oddS oddT adjacent window

end OMA.R_oeis_a359795_R1_H2_R3_H1_R1
