import W96FiniteDeletion

/-! Finite combinatorics for combining scaled Sidon blocks. Distinct pairs of
block tags have separated sum intervals. Deleting physical points costs at
most one shared index per point, independent of the number of copies. -/

namespace W96MatchedBlocks

open Finset

/-- If every physical point identifies its shared input label uniquely,
removing a finite set of points discards at most that many shared labels. -/
theorem common_indices {ι α β : Type*} (I : Finset ι) (B : Finset α)
    (mark : ι → α → β) (R : Finset β)
    (decodes : ∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ B, ∀ y ∈ B, mark i x = mark j y → x = y) :
    ∃ E ⊆ B, B.card ≤ E.card + R.card ∧ ∀ x ∈ E, ∀ i ∈ I, mark i x ∉ R := by
  classical
  let bad := B.filter (fun x => ∃ i ∈ I, mark i x ∈ R)
  have witness (x : {x // x ∈ bad}) : ∃ i ∈ I, mark i x.1 ∈ R :=
    (mem_filter.mp x.2).2
  let index (x : {x // x ∈ bad}) := (witness x).choose
  have spec (x : {x // x ∈ bad}) : index x ∈ I ∧ mark (index x) x.1 ∈ R :=
    (witness x).choose_spec
  have size : bad.attach.card ≤ R.card := by
    apply card_le_card_of_injOn (fun x : {x // x ∈ bad} => mark (index x) x.1)
    · exact fun x _ => (spec x).2
    · intro x _ y _ eqn
      apply Subtype.ext
      exact decodes _ (spec x).1 _ (spec y).1 _ (mem_filter.mp x.2).1 _
        (mem_filter.mp y.2).1 eqn
  rw [card_attach] at size
  have union : B ⊆ (B \ bad) ∪ bad := by
    intro x hx
    by_cases mem : x ∈ bad
    · exact mem_union_right _ mem
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,mem⟩)
  have count := (card_le_card union).trans (card_union_le (B \ bad) bad)
  refine ⟨B \ bad, sdiff_subset, by omega, ?_⟩
  intro x hx i hi removed
  exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, i, hi, removed⟩)

/-- A Sidon family of block tags, separated by a carry-free scale, reduces
the union property to uniqueness of sums within each fixed pair of blocks. -/
theorem tagged_sidon (I : Set ℕ) (B : ℕ → Set ℕ) {L : ℕ} (pos : 0 < L)
    (tags : IsSidon I) (each : ∀ i ∈ I, IsSidon (B i))
    (small : ∀ i ∈ I, ∀ j ∈ I, ∀ a ∈ B i, ∀ b ∈ B j, a+b < L)
    (mixed : ∀ i ∈ I, ∀ j ∈ I, i≠j → ∀ a ∈ B i, ∀ b ∈ B i,
      ∀ x ∈ B j, ∀ y ∈ B j, a+x=b+y → a=b ∧ x=y) :
    IsSidon {n : ℕ | ∃ i ∈ I, ∃ x ∈ B i, n=i*L+x} := by
  have fixed {i j a b x y : ℕ} (hi : i ∈ I) (hj : j ∈ I) (ha : a ∈ B i)
      (hb : b ∈ B i) (hx : x ∈ B j) (hy : y ∈ B j) (eqn : a+x=b+y) :
      (i*L+a=i*L+b ∧ j*L+x=j*L+y) ∨ (i*L+a=j*L+y ∧ j*L+x=i*L+b) := by
    by_cases same : i=j
    · subst j
      rcases each i hi a ha b hb x hx y hy eqn with h | h <;> omega
    · obtain ⟨rfl,rfl⟩ := mixed i hi j hj same a ha b hb x hx y hy eqn
      exact Or.inl ⟨rfl,rfl⟩
  rintro _ ⟨i,hi,a,ha,rfl⟩ _ ⟨j,hj,b,hb,rfl⟩ _ ⟨k,hk,c,hc,rfl⟩ _ ⟨l,hl,d,hd,rfl⟩ eqn
  have packed : L*(i+k)+(a+c)=L*(j+l)+(b+d) := by
    calc
      _ = (i*L+a)+(k*L+c) := by ring
      _ = (j*L+b)+(l*L+d) := eqn
      _ = _ := by ring
  have residues := congrArg (· % L) packed
  simp only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (small i hi k hk a ha c hc),
    Nat.mod_eq_of_lt (small j hj l hl b hb d hd)] at residues
  rw [residues] at packed
  have tagEq := Nat.eq_of_mul_eq_mul_left pos (Nat.add_right_cancel packed)
  rcases tags i hi j hj k hk l hl tagEq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact fixed hi hk ha hb hc hd residues
  · rcases fixed hi hk ha hd hc hb (by omega : a+c=d+b) with h | h
    · exact Or.inr h
    · exact Or.inl h

private theorem strip_power {u x y : ℕ} (hu : 0 < u) (hx : ¬u ∣ x) (hy : ¬u ∣ y)
    (a b : ℕ) (eqn : u^a*x=u^b*y) : a=b ∧ x=y := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact ⟨rfl, by simpa using eqn⟩
    | succ b =>
      have eqx : x = u*(u^b*y) := by simpa only [pow_zero, one_mul, pow_succ', Nat.mul_assoc] using eqn
      exact (hx ⟨_,eqx⟩).elim
  | succ a ih =>
    cases b with
    | zero =>
      have eqy : y = u*(u^a*x) := by simpa only [pow_zero, one_mul, pow_succ', Nat.mul_assoc] using eqn.symm
      exact (hy ⟨_,eqy⟩).elim
    | succ b =>
      have e : u*(u^a*x)=u*(u^b*y) := by simpa only [pow_succ', Nat.mul_assoc] using eqn
      obtain ⟨hab, hxy⟩ := ih b (Nat.eq_of_mul_eq_mul_left hu e)
      exact ⟨congrArg Nat.succ hab, hxy⟩

/-- A positive difference divisible by neither p nor s identifies both
semigroup exponents in pᵃsᵇd, when p is prime and does not divide s.
The second generator s need not be prime. -/
theorem unique_grade {p s d e a b c f : ℕ} (prime : p.Prime) (sp : 0 < s)
    (ps : ¬p ∣ s) (pd : ¬p ∣ d) (pe : ¬p ∣ e) (sd : ¬s ∣ d) (se : ¬s ∣ e)
    (eqn : (p^a*s^b)*d=(p^c*s^f)*e) : a=c ∧ b=f ∧ d=e := by
  have primitive (k x : ℕ) (hx : ¬p ∣ x) : ¬p ∣ s^k*x := by
    intro divides
    rcases prime.dvd_mul.mp divides with power | dx
    · exact ps (prime.dvd_of_dvd_pow power)
    · exact hx dx
  obtain ⟨ha, rest⟩ := strip_power prime.pos (primitive b d pd) (primitive f e pe)
    a c (by simpa only [Nat.mul_assoc] using eqn)
  exact ⟨ha, strip_power sp sd se b f rest⟩

end W96MatchedBlocks
