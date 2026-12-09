import Mathlib

/-! An unbounded sufficient criterion for the first divisor alternative in Sierpiński R2.H2. -/

namespace Sierpinski.OffsetDivisors

/-- All residue classes represented by divisors of n. -/
noncomputable def residues (m n : ℕ) [NeZero m] : Finset (ZMod m) := by
  classical
  exact Finset.univ.filter (fun z => ∃ d : ℕ, d ∣ n ∧ (d : ZMod m) = z)

theorem mem_residues {m n : ℕ} [NeZero m] {z : ZMod m} :
    z ∈ residues m n ↔ ∃ d : ℕ, d ∣ n ∧ (d : ZMod m) = z := by
  classical
  simp [residues]

def Opposite (m n : ℕ) : Prop :=
  ∃ a b : ℕ, a ∣ n ∧ b ∣ n ∧ m ∣ a + b

theorem opposite_mono {m n N : ℕ} (hd : n ∣ N) (h : Opposite m n) :
    Opposite m N := by
  obtain ⟨a,b,ha,hb,hab⟩ := h
  exact ⟨a,b,ha.trans hd,hb.trans hd,hab⟩

theorem residues_mono {m n N : ℕ} [NeZero m] (hd : n ∣ N) :
    residues m n ⊆ residues m N := by
  intro z hz
  obtain ⟨d,hd',rfl⟩ := mem_residues.mp hz
  exact mem_residues.mpr ⟨d,hd'.trans hd,rfl⟩

theorem one_mem (m n : ℕ) [NeZero m] : (1 : ZMod m) ∈ residues m n :=
  mem_residues.mpr ⟨1,one_dvd _,Nat.cast_one⟩

theorem mul_mem {m n : ℕ} [NeZero m] (q : ℕ) {z : ZMod m}
    (hz : z ∈ residues m n) :
    z * (q : ZMod m) ∈ residues m (q*n) := by
  obtain ⟨d,⟨c,hc⟩,rfl⟩ := mem_residues.mp hz
  refine mem_residues.mpr ⟨d*q,⟨c,?_⟩,Nat.cast_mul _ _⟩
  rw [hc]
  ring

/-- A factor which has a power equal to minus one either grows the divisor
residue set or has already produced two opposite divisors. -/
theorem step {m n q : ℕ} [NeZero m] (hq : ∃ j : ℕ, (q : ZMod m)^j = -1)
    (hno : ¬ Opposite m (q*n)) :
    (residues m n).card < (residues m (q*n)).card := by
  classical
  have hdiv : n ∣ q*n := ⟨q,Nat.mul_comm q n⟩
  have inc := residues_mono (m := m) hdiv
  apply Finset.card_lt_card
  apply lt_of_le_of_ne inc
  intro heq
  have hp : ∀ i : ℕ, (q : ZMod m)^i ∈ residues m n := by
    intro i
    induction i with
    | zero => simpa using one_mem m n
    | succ i hi =>
      rw [pow_succ]
      rw [heq]
      exact mul_mem q hi
  obtain ⟨i,hi⟩ := hq
  have hneg := hp i
  rw [hi] at hneg
  obtain ⟨a,ha,haval⟩ := mem_residues.mp hneg
  apply hno
  refine ⟨a,1,ha.trans hdiv,one_dvd _,(ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  simp [haval]

/-- Opposite-free divisor residue sets occupy at most half the residue classes. -/
theorem half_bound {m n : ℕ} [NeZero m] (hno : ¬ Opposite m n) :
    2*(residues m n).card ≤ m := by
  classical
  let s := residues m n
  let t := s.image (fun x => -x)
  have dis : Disjoint s t := by
    apply Finset.disjoint_left.mpr
    intro z hz hzt
    obtain ⟨y,hy,hyz⟩ := Finset.mem_image.mp hzt
    obtain ⟨a,ha,haval⟩ := mem_residues.mp hz
    obtain ⟨b,hb,hbval⟩ := mem_residues.mp hy
    apply hno
    refine ⟨a,b,ha,hb,(ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
    rw [Nat.cast_add,haval,hbval,← hyz]
    exact neg_add_cancel y
  have ht : t.card = s.card :=
    Finset.card_image_of_injective s (fun _ _ h => neg_injective h)
  have h := Finset.card_le_univ (s ∪ t)
  rw [Finset.card_union_of_disjoint dis,ht,ZMod.card] at h
  simpa [two_mul,s] using h

theorem length_bound {m : ℕ} [NeZero m] (L : List ℕ)
    (hL : ∀ q ∈ L, ∃ j : ℕ, (q : ZMod m)^j = -1)
    (hno : ¬ Opposite m L.prod) :
    L.length + 1 ≤ (residues m L.prod).card := by
  induction L with
  | nil =>
    have h := Finset.card_pos.mpr ⟨1,one_mem m 1⟩
    simpa using h
  | cons q tail ih =>
    have hdiv : tail.prod ∣ q*tail.prod := ⟨q,Nat.mul_comm q tail.prod⟩
    have hqt := hL q (List.mem_cons_self ..)
    have ht := ih (fun z hz => hL z (List.mem_cons_of_mem _ hz))
      (fun hp => hno (opposite_mono hdiv hp))
    have hg := step (n := tail.prod) hqt hno
    simp only [List.length_cons,List.prod_cons] at *
    omega

/-- Repetitions of factors are allowed. The modulus and x need not be prime. -/
theorem opposite_of_factors {m x : ℕ} [NeZero m] (L : List ℕ)
    (hL : ∀ q ∈ L, ∃ j : ℕ, (q : ZMod m)^j = -1)
    (hdiv : L.prod ∣ x) (hlen : m < 2*(L.length+1)) :
    Opposite m x := by
  by_contra hn
  have hx : ¬ Opposite m L.prod := fun h => hn (opposite_mono hdiv h)
  have hg := length_bound L hL hx
  have hc := half_bound hx
  omega

/-- Exact unweighted conclusion of the canonical R2.H2 whenever one offset
has sufficiently many usable factors. -/
theorem registered_witness {p m x : ℕ} [NeZero m]
    (hpos : 0 < m) (heq : p + m = 5*x) (hcap : m ≤ 2*p) (L : List ℕ)
    (hL : ∀ q ∈ L, ∃ j : ℕ, (q : ZMod m)^j = -1)
    (hdiv : L.prod ∣ x) (hlen : m < 2*(L.length+1)) :
    ∃ x : ℕ, p < 5*x ∧ 5*x ≤ 3*p ∧ ∃ a b : ℕ, a ∣ x ∧ b ∣ x ∧
      ((5*x-p) ∣ a+b ∨ (5*x-p) ∣ a+p*b) := by
  obtain ⟨a,b,ha,hb,hab⟩ := opposite_of_factors L hL hdiv hlen
  have hoff : 5*x-p=m := by omega
  exact ⟨x,by omega,by omega,a,b,ha,hb,Or.inl (by simpa only [hoff] using hab)⟩

end Sierpinski.OffsetDivisors
