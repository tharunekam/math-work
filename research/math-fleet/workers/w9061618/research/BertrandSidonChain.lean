import PrimeParabola
import SparseSidonCriterion
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic

/-!
Bertrand's postulate controls the gaps between successive Erdős–Turán blocks.
The constants in both endpoint and intervening-cutoff bounds are independent of
the prescribed finite initial Sidon set.
-/

namespace DenseSidon.BertrandChain
open DenseSidon.Greedy DenseSidon.Blocks DenseSidon.Sparse

private structure Stage where
  mem : ℕ → Prop
  cap : ℕ
  two : 2 ≤ cap
  bounded : ∀ x, mem x → 0 < x ∧ x ≤ cap
  sidon : Sidon mem

private noncomputable def nextPrime (s : Stage) : ℕ :=
  (Nat.exists_prime_lt_and_le_two_mul s.cap (by have := s.two; omega)).choose

private theorem next_spec (s : Stage) :
    (nextPrime s).Prime ∧ s.cap < nextPrime s ∧ nextPrime s ≤ 2*s.cap :=
  (Nat.exists_prime_lt_and_le_two_mul s.cap (by have := s.two; omega)).choose_spec

private noncomputable def extend (s : Stage) : Stage := by
  let p := nextPrime s
  let L := 2*p*p
  obtain ⟨hp,above,_⟩ := next_spec s
  have oldBound : s.cap < p := above
  have two : 2 < p := lt_of_le_of_lt s.two oldBound
  have pl : 2*p ≤ L := by
    have h := Nat.mul_le_mul_left (2*p) (show 1≤p by omega)
    simpa only [Nat.mul_one] using h
  have bound (x : ℕ) (hx : primeBlock p x) : x+p < L := by
    obtain ⟨i,hi,rfl⟩ := hx
    exact parabola_bound hi
  have spacing (x y : ℕ) (hx : primeBlock p x) (hy : primeBlock p y) (lt : x<y) :
      x+s.cap < y := by
    obtain ⟨i,hi,rfl⟩ := hx
    obtain ⟨j,hj,rfl⟩ := hy
    rcases lt_trichotomy i j with less | eq | more
    · have := parabola_spacing (p:=p) (by omega) less; omega
    · subst j; omega
    · have := parabola_spacing (p:=p) (by omega) more; omega
  refine ⟨appendAt s.mem (primeBlock p) L, L+L, by omega, ?_, ?_⟩
  · intro x hx
    rcases hx with old | ⟨b,hb,rfl⟩
    · have h := s.bounded x old; omega
    · have h := bound b hb; omega
  · exact sidon_appendAt (U:=L-p-1) s.sidon
      (primeBlock_sidon two (fun _ _ => hp.dvd_mul.mp))
      (fun x hx => (s.bounded x hx).2)
      (fun x hx => by have := bound x hx; omega) (by omega) (by omega) spacing

private noncomputable def stages (seed : Stage) : ℕ → Stage
  | 0 => seed
  | n+1 => extend (stages seed n)

private def members (s : Stage) (x : ℕ) : Prop := ∃ n, (stages s n).mem x

private theorem cap_step (s : Stage) (n : ℕ) :
    (stages s (n+1)).cap = 4*(nextPrime (stages s n))^2 := by
  let p := nextPrime (stages s n)
  change 2*p*p+2*p*p = 4*p^2
  ring

private theorem cap_increases (s : Stage) (n : ℕ) :
    (stages s n).cap < (stages s (n+1)).cap := by
  rw [cap_step]
  have h := (next_spec (stages s n)).2.1
  have hp := (stages s n).two
  nlinarith [Nat.le_mul_self (nextPrime (stages s n))]

private theorem cap_ge_index (s : Stage) (n : ℕ) : n ≤ (stages s n).cap := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => have h := cap_increases s n; omega

private theorem persists (s : Stage) {n m x : ℕ}
    (le : n≤m) (hx : (stages s n).mem x) : (stages s m).mem x := by
  induction le with
  | refl => exact hx
  | step i ih => exact Or.inl ih

private theorem union_sidon (s : Stage) : Sidon (members s) := by
  rintro a b c d ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ ⟨l,hl⟩ eq
  let n := i+j+k+l
  exact (stages s n).sidon a b c d
    (persists s (by dsimp [n]; omega) hi) (persists s (by dsimp [n]; omega) hj)
    (persists s (by dsimp [n]; omega) hk) (persists s (by dsimp [n]; omega) hl) eq

private theorem seed_prefix (s : Stage) {x : ℕ} (hx : x≤s.cap) :
    members s x ↔ s.mem x := by
  have below : ∀ n, s.cap ≤ (stages s n).cap := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact ih.trans (cap_increases s n).le
  constructor
  · rintro ⟨n,hn⟩
    induction n with
    | zero => exact hn
    | succ n ih =>
      rcases hn with old | ⟨b,_,eq⟩
      · exact ih old
      · let p := nextPrime (stages s n)
        have lt : (stages s n).cap < p := (next_spec _).2.1
        have h := below n
        change x = 2*p*p+b at eq
        nlinarith [Nat.le_mul_self p]
  · exact fun h => ⟨0,h⟩

private theorem points_at_end (s : Stage) (n : ℕ) :
    nextPrime (stages s n) ≤ count (members s) (stages s (n+1)).cap := by
  let p := nextPrime (stages s n)
  let L := 2*p*p
  let g := fun i => L+parabola p i
  have pos : 0 < p := by
    have h := (next_spec (stages s n)).2.1
    have h' := (stages s n).two
    dsimp [p]; omega
  have different {i j : ℕ} (eq : g i=g j) : i=j := by
    change L+parabola p i=L+parabola p j at eq
    rcases lt_trichotomy i j with h | h | h
    · have := parabola_spacing pos h; omega
    · exact h
    · have := parabola_spacing pos h; omega
  let xs := (List.range p).map g
  have unique : xs.Nodup := List.pairwise_map.mpr
    (List.nodup_range.imp_of_mem (fun _ _ ne eq => ne (different eq)))
  have cover : xs ⊆ points (members s) (stages s (n+1)).cap := by
    rintro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have hi' := List.mem_range.mp hi
    have upper := parabola_bound (p:=p) hi'
    have hpos : 0<L := Nat.mul_pos (by omega : 0<2*p) pos
    have mem : members s (g i) := ⟨n+1,Or.inr ⟨parabola p i,⟨i,hi',rfl⟩,rfl⟩⟩
    have hcap : (stages s (n+1)).cap = L+L := rfl
    have small : g i ≤ (stages s (n+1)).cap := by
      change parabola p i+p<L at upper
      rw [hcap]; dsimp [g]; omega
    have positive : 0<g i := by dsimp [g]; omega
    simp [points,Nat.lt_succ_iff,small,positive,mem]
  simpa [xs,count] using unique.length_le_of_subset cover

private theorem bracket (D : ℕ → ℕ) (N n : ℕ)
    (lo : D 1≤N) (hi : N<D (n+2)) :
    ∃ k, D (k+1)≤N ∧ N<D (k+2) := by
  induction n with
  | zero => exact ⟨0,lo,hi⟩
  | succ n ih =>
    by_cases prior : N<D (n+2)
    · exact ih prior
    · exact ⟨n+1,Nat.le_of_not_gt prior,hi⟩

private theorem all_cutoffs (s : Stage) {N : ℕ} (large : (stages s 1).cap ≤ N) :
    N ≤ 256*(count (members s) N)^4 := by
  have wide := cap_ge_index s (N+2)
  obtain ⟨k,lower,upper⟩ := bracket (fun n => (stages s n).cap) N N large (by omega)
  let p := nextPrime (stages s k)
  let q := nextPrime (stages s (k+1))
  let A := count (members s) N
  have prev : (stages s (k+1)).cap = 4*p^2 := cap_step s k
  have next : (stages s (k+2)).cap = 4*q^2 := cap_step s (k+1)
  have seen : p ≤ A := (points_at_end s k).trans (count_mono _ lower)
  have small : q ≤ 8*p^2 := by
    have h := (next_spec (stages s (k+1))).2.2
    change q ≤ 2*(stages s (k+1)).cap at h
    rw [prev] at h
    omega
  change N < (stages s (k+2)).cap at upper
  calc
    N ≤ 4*q^2 := by omega
    _ ≤ 4*(8*p^2)^2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left small 2)
    _ = 256*p^4 := by ring
    _ ≤ 256*A^4 := Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left seen 4)

private theorem cap_monotone (s : Stage) {n m : ℕ} (h : n≤m) :
    (stages s n).cap ≤ (stages s m).cap := by
  induction h with
  | refl => exact le_rfl
  | step i ih => exact ih.trans (cap_increases s i).le

/-- The following block starts strictly past the square of the current cap.
All later stages leave the entire intervening interval empty. -/
private theorem through_squared_cap (s : Stage) (n : ℕ) {x : ℕ}
    (low : x ≤ (stages s n).cap^2) : members s x ↔ (stages s n).mem x := by
  constructor
  · rintro ⟨m,hm⟩
    by_cases early : m≤n
    · exact persists s early hm
    · have strip (k : ℕ) : (stages s (n+k)).mem x → (stages s n).mem x := by
        induction k with
        | zero => exact fun h => h
        | succ k ih =>
          rintro (old | ⟨b,_,eq⟩)
          · exact ih old
          · let p := nextPrime (stages s (n+k))
            have cap := cap_monotone s (Nat.le_add_right n k)
            have above : (stages s (n+k)).cap < p := (next_spec _).2.1
            have sq := Nat.pow_le_pow_left (cap.trans above.le) 2
            have pos : 0<p*p := Nat.mul_pos (by omega) (by omega)
            change x = 2*p*p+b at eq
            nlinarith
      exact strip (m-n) (by simpa only [Nat.add_sub_of_le (by omega : n≤m)] using hm)
  · exact fun hx => ⟨n,hx⟩

private theorem gap_count (s : Stage) (n : ℕ) :
    (count (members s) ((stages s (n+1)).cap^2))^4 ≤ (stages s (n+1)).cap^2 := by
  let D := (stages s n).cap
  let p := nextPrime (stages s n)
  let N := (stages s (n+1)).cap^2
  let g := fun i => 2*p*p + parabola p i
  let allPoints := (List.range D).map Nat.succ ++ (List.range p).map g
  have subset : points (members s) N ⊆ allPoints := by
    intro x hx
    have info : x≤N ∧ 0<x ∧ members s x := by
      simpa [points,Nat.lt_succ_iff] using hx
    have alive := (through_squared_cap s (n+1) info.1).mp info.2.2
    rcases alive with old | ⟨b,⟨i,hi,rfl⟩,eq⟩
    · have bound : x≤D := ((stages s n).bounded x old).2
      have pos := info.2.1
      exact List.mem_append_left _ (List.mem_map.mpr
        ⟨x-1,List.mem_range.mpr (by omega),by omega⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,eq.symm⟩)
  have uniq : (points (members s) N).Nodup := List.nodup_range.filter _
  have cnt : count (members s) N ≤ D+p := by
    simpa [count,allPoints] using uniq.length_le_of_subset subset
  have old : D<p := (next_spec _).2.1
  have atMost : count (members s) N ≤ 2*p := by omega
  calc
    (count (members s) N)^4 ≤ (2*p)^4 := Nat.pow_le_pow_left atMost 4
    _ = (stages s (n+1)).cap^2 := by rw [cap_step]; dsimp [p]; ring

/-- Every prescribed finite positive Sidon seed extends to one unbounded Sidon
set attaining a fourth-power bound everywhere beyond a threshold and the
square-root bound of constant one half on arbitrarily large endpoints. At other
arbitrarily large cutoffs, the fourth-power order is sharp for that same set. -/
theorem seeded_quarter_and_half_exact (P : ℕ → Prop) (B : ℕ)
    (bounded : ∀ x, P x → 0<x ∧ x≤B) (ps : Sidon P) :
    ∃ A : ℕ → Prop, (∀ x, x≤B → (A x ↔ P x)) ∧ Sidon A ∧
      (∀ M, ∃ x, M<x ∧ A x) ∧
      (∃ T, ∀ N, T≤N → N≤256*(count A N)^4) ∧
      (∀ M, ∃ N, M<N ∧ N≤4*(count A N)^2) ∧
      ∀ M, ∃ N, M<N ∧ (count A N)^4≤N := by
  let s : Stage := ⟨P,max 2 B,le_max_left _ _,
    fun x hx => ⟨(bounded x hx).1,(bounded x hx).2.trans (le_max_right _ _)⟩,ps⟩
  refine ⟨members s, fun x hx => seed_prefix s (hx.trans (le_max_right 2 B)),
    union_sidon s, ?_, ⟨(stages s 1).cap,fun _ h => all_cutoffs s h⟩, ?_, ?_⟩
  · intro M
    let p := nextPrime (stages s M)
    have above : (stages s M).cap < p := (next_spec _).2.1
    have ge := cap_ge_index s M
    have positive : 0<p := by omega
    refine ⟨2*p*p + parabola p 0, ?_, M+1, Or.inr ⟨_,⟨0,positive,rfl⟩,rfl⟩⟩
    nlinarith [Nat.le_mul_self p]
  · intro M
    have ge := cap_ge_index s (M+1)
    refine ⟨(stages s (M+1)).cap, by omega, ?_⟩
    calc
      (stages s (M+1)).cap = 4*(nextPrime (stages s M))^2 := cap_step s M
      _ ≤ _ := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (points_at_end s M) 2)

  · intro M
    let D := (stages s (M+1)).cap
    have ge : M+1≤D := cap_ge_index s (M+1)
    refine ⟨D^2, ?_, gap_count s M⟩
    nlinarith [Nat.le_mul_self D]

/-- Every prescribed finite positive Sidon seed extends to one unbounded Sidon
set attaining a fourth-power bound everywhere beyond a threshold and the
square-root bound of constant one half on arbitrarily large endpoints. -/
theorem seeded_fourth_power_and_square_root (P : ℕ → Prop) (B : ℕ)
    (bounded : ∀ x, P x → 0<x ∧ x≤B) (ps : Sidon P) :
    ∃ A : ℕ → Prop, (∀ x, x≤B → (A x ↔ P x)) ∧ Sidon A ∧
      (∀ M, ∃ x, M<x ∧ A x) ∧
      (∃ T, ∀ N, T≤N → N≤256*(count A N)^4) ∧
      ∀ M, ∃ N, M<N ∧ N≤4*(count A N)^2 := by
  obtain ⟨A,seed,sidon,infinite,lower,peaks,_⟩ :=
    seeded_quarter_and_half_exact P B bounded ps
  exact ⟨A,seed,sidon,infinite,lower,peaks⟩

end DenseSidon.BertrandChain

#print axioms DenseSidon.BertrandChain.seeded_quarter_and_half_exact
#print axioms DenseSidon.BertrandChain.seeded_fourth_power_and_square_root
