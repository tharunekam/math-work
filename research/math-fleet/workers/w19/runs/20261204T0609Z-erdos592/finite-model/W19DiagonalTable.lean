/- SPDX-License-Identifier: Apache-2.0
A single Builder subsequence predicts successively longer finite prefixes
of any countable sequence of finite terminal observations after the first
Builder move. The first move and the subsequent play use the same sequence.
Underlying game and thinning argument from the accepted Erdős 591 proof,
@aliuyar1234, upstream 618a8ba165fb9d0097808c5bf546444d1790f289.
-/
import W19GamePrediction
namespace W19DiagonalTable
open Set Filter W19GamePrediction

def matchPrefix {A C : Type} (P : A → Prop) (q : ℕ → A → C) (u : ℕ → C) (n : ℕ) (a : A) :=
  P a ∧ ∀ i<n, q i a = u i

private theorem valueMono {A : Type} (t : LabelledGame A) {P Q : A → Prop}
    (le : ∀ x, P x → Q x) (h : (t.score P).value) : (t.score Q).value := by
  induction t with
  | terminal => exact le _ h
  | architect t ih => obtain ⟨n,hh⟩ := h; exact ⟨n,ih n hh⟩
  | builder t ih => exact h.mono (fun n hh => ih n hh)

theorem compatible {A C : Type} [Finite C] [Inhabited C] (t : LabelledGame A)
    (P : A → Prop) (q : ℕ → A → C) (win : (t.score P).value) :
    ∃ u : ℕ → C, ∀ n, (t.score (matchPrefix P q u n)).value := by
  classical
  let S (n : ℕ) := {u : ℕ → C // (t.score (matchPrefix P q u n)).value}
  have extend (n : ℕ) (s : S n) : ∃ z : S (n+1), ∀ i<n,z.val i=s.val i := by
    let cond (c : C) (a : A) := matchPrefix P q s.val n a ∧ q n a = c
    have any : (t.score (fun a => ∃ c, cond c a)).value :=
      valueMono t (fun a h => ⟨q n a,h,rfl⟩) s.property
    obtain ⟨c,hc⟩ := (t.valueFiniteUnion cond).mp any
    let v := fun i => if i=n then c else s.val i
    refine ⟨⟨v,valueMono t (fun a ha => ?_) hc⟩,fun i hi => if_neg (Nat.ne_of_lt hi)⟩
    refine ⟨ha.1.1,fun i hi => ?_⟩
    by_cases e : i=n
    · simpa [v,e] using ha.2
    · exact (ha.1.2 i (by omega)).trans (if_neg e).symm
  let step (n : ℕ) (s : S n) := (extend n s).choose
  let seq (n : ℕ) : S n := Nat.rec ⟨fun _ => default,valueMono t (fun a h => ⟨h,by simp⟩) win⟩ step n
  have adjacent (n i : ℕ) (hi : i<n) : (seq (n+1)).val i=(seq n).val i :=
    (extend n (seq n)).choose_spec i hi
  have stable (n i : ℕ) (hi : i<n) : (seq n).val i=(seq (i+1)).val i := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases e : i=n
      · subst i; rfl
      · have lt : i<n := by omega
        exact (adjacent n i lt).trans (ih lt)
  refine ⟨fun i => (seq (i+1)).val i,fun n => valueMono t (fun a ha => ?_) (seq n).property⟩
  exact ⟨ha.1,fun i hi => (ha.2 i hi).trans (stable n i hi)⟩

private theorem thinWith (g : PairGame) (A : ℕ → Set ℕ) (mem : ∀ n,A n ∈ hyperfilter ℕ) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ n, f n ∈ A n) ∧
      ∀ p : List ℕ, ∀ᶠ k in atTop, f k ∈ (g.position p).allowed := by
  classical
  let idx := Encodable.encode (α := List ℕ)
  let B (i : ℕ) := (g.position ((Encodable.decode (α := List ℕ) i).getD [])).allowed
  have pick (n b : ℕ) : ∃ x : ℕ, b<x ∧ x∈A n ∧ ∀ i≤n,x∈B i := by
    have big : ∀ᶠ x : ℕ in hyperfilter ℕ, b<x := Nat.hyperfilter_le_atTop (eventually_gt_atTop b)
    have allB : ∀ᶠ x : ℕ in hyperfilter ℕ, ∀ i∈Finset.range (n+1), x∈B i :=
      (Finset.eventually_all _).mpr (fun i _ => PairGame.allowed_mem _)
    obtain ⟨x,⟨hx,ha⟩,hb⟩ := ((big.and (mem n)).and allB).exists
    exact ⟨x,hx,ha,fun i hi => hb i (Finset.mem_range.mpr (by omega))⟩
  choose next hn ha hb using pick
  let f : ℕ → ℕ := Nat.rec (next 0 0) (fun k last => next (k+1) last)
  refine ⟨f,strictMono_nat_of_lt_succ (fun k => hn (k+1) (f k)),?_,?_⟩
  · intro n
    cases n with
    | zero => exact ha 0 0
    | succ n => exact ha (n+1) (f n)
  · intro p
    filter_upwards [eventually_ge_atTop (idx p+1)] with k hk
    cases k with
    | zero => omega
    | succ k =>
      have ok := hb (k+1) (f k) (idx p) (by omega)
      simpa [f,B,idx] using ok

private theorem realizeOn (f : ℕ → ℕ) (t : PairGame)
    (keep : ∀ p : List ℕ, ∀ᶠ k in atTop, f k ∈ (t.position p).allowed)
    (h : t.value) : t.outcome f true := by
  induction t with
  | terminal => exact h
  | architect t ih =>
    obtain ⟨i,hi⟩ := h
    exact ⟨i,ih i (fun p => keep (i::p)) hi⟩
  | builder t ih =>
    exact (keep []).mono fun k hk => ih _ (fun p => keep (f k::p)) (hk.mpr h)

/-- From a genuinely winning exposed Builder move choose a single sparse
sequence. At its n-th possible move, its child wins the first n entries
on that very same subsequence, while retaining the original payoff. -/
theorem diagonalValue {A C : Type} [Finite C] [Inhabited C] (t : ℕ → LabelledGame A)
    (P : A → Prop) (q : ℕ → A → C) (h : ((LabelledGame.builder t).score P).value) :
    ∃ (f : ℕ → ℕ) (u : ℕ → C), StrictMono f ∧
      ∀ n, ((t (f n)).score (matchPrefix P q u n)).outcome f true := by
  obtain ⟨u,hu⟩ := compatible (.builder t) P q h
  let game := PairGame.architect (fun n => ((LabelledGame.builder t).score (matchPrefix P q u n)))
  obtain ⟨f,hf,ha,keep⟩ := thinWith game
    (fun n => {m | ((t m).score (matchPrefix P q u n)).value}) hu
  exact ⟨f,u,hf,fun n => realizeOn f _ (fun p => keep (n::f n::p)) (ha n)⟩

private theorem identityValue (p : PairGame) (h : p.outcome id true) : p.value := by
  induction p with
  | terminal => exact h
  | architect t ih => obtain ⟨i,hi⟩ := h; exact ⟨i,ih _ hi⟩
  | builder t ih => exact Nat.hyperfilter_le_atTop (h.mono fun i hi => ih i hi)

private theorem reindexOutcome {A : Type} (t : LabelledGame A) (P : A → Prop) (f g : ℕ → ℕ) :
    ((t.reindex f).score P).outcome g true ↔ (t.score P).outcome (f ∘ g) true := by
  induction t with
  | terminal => rfl
  | architect t ih => change (∃ i,_) ↔ (∃ i,_); exact exists_congr ih
  | builder t ih =>
    change (∀ᶠ i in atTop, (((t (f (g i))).reindex f).score P).outcome g true) ↔ _
    simp_rw [ih]
    rfl

/-- The thinning is relative to the already authorized winning sequence
f and hence preserves every concurrently winning residual. -/
theorem diagonal {A C J : Type} [Finite C] [Inhabited C] (t : ℕ → LabelledGame A)
    (P : A → Prop) (q : ℕ → A → C) (f : ℕ → ℕ)
    (h : (((LabelledGame.builder t).score P).outcome f true))
    (other : J → PairGame) (keep : ∀ j,(other j).outcome f true) :
    ∃ (g : ℕ → ℕ) (u : ℕ → C), StrictMono g ∧
      (∀ n, ((t (f (g n))).score (matchPrefix P q u n)).outcome (f ∘ g) true) ∧
      ∀ j,(other j).outcome (f ∘ g) true := by
  have h' := identityValue _ ((reindexOutcome (.builder t) P f id).mpr h)
  obtain ⟨g,u,hg,win⟩ := diagonalValue (fun i => (t (f i)).reindex f) P q h'
  exact ⟨g,u,hg,fun n => (reindexOutcome _ _ _ _).mp (win n),
    fun j => PairGame.outcomeSubsequence _ f g hg true (keep j)⟩
end W19DiagonalTable
