import VaughanDivisorNormalForms

/-! Prime reductions for the two weighted-divisor branches separately and for
their disjunction. The only unbounded family of primes needed in any of the
three converse directions consists of the primes congruent to one modulo five. -/

namespace SierpinskiNormalForms

theorem first_window {n x a b : ℕ} (lo : n < 5*x) (da : a ∣ x) (db : b ∣ x)
    (hit : 5*x-n ∣ a+b) : 3*x ≤ n := by
  have px : 0<x := by omega
  have pa := Nat.pos_of_dvd_of_pos da px
  have ha := Nat.le_of_dvd px da
  have hb := Nat.le_of_dvd px db
  have hd := Nat.le_of_dvd (by omega : 0<a+b) hit
  omega

theorem first_small_obstructions {n : ℕ} (bad : n=1 ∨ n=2 ∨ n=5 ∨ n=10) :
    ¬branch n 1 := by
  rintro ⟨x,a,b,lo,hi,da,db,hit⟩
  have fit : 5*x-n ∣ a+b := by simpa only [Nat.one_mul] using hit
  have window := first_window lo da db fit
  rcases bad with a1 | a2 | a5 | a10
  · omega
  · omega
  · omega
  · subst n
    have ex : x=3 := by omega
    subst x
    have aa := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp da
    have bb := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp db
    rcases aa with h | h <;> rcases bb with j | j <;> subst a <;> subst b <;> norm_num [Nat.dvd_iff_mod_eq_zero] at fit

theorem first_of_divisor {m n : ℕ} (hn : 0<n) (d : m∣n) (h : branch m 1) : branch n 1 := by
  obtain ⟨k,ek⟩ := d
  have hk : 0<k := Nat.pos_of_dvd_of_pos ⟨m,by rw [ek]; ring⟩ hn
  simpa only [ek,Nat.mul_comm m k] using branch_scale_same hk h

theorem second_of_divisor {m n : ℕ} (hn : 0<n) (d : m∣n) (h : branch m m) : branch n n := by
  obtain ⟨k,ek⟩ := d
  have hk : 0<k := Nat.pos_of_dvd_of_pos ⟨m,by rw [ek]; ring⟩ hn
  simpa only [ek,Nat.mul_comm m k] using branch_scale_weight hk h

theorem weighted_iff_branches {n : ℕ} : SierpinskiVaughan.weighted n ↔ branch n 1 ∨ branch n n := by
  constructor
  · rintro ⟨x,lo,hi,a,b,da,db,h|h⟩
    · exact Or.inl ⟨x,a,b,lo,hi,da,db,by simpa only [Nat.one_mul] using h⟩
    · exact Or.inr ⟨x,a,b,lo,hi,da,db,h⟩
  · rintro (⟨x,a,b,lo,hi,da,db,h⟩|⟨x,a,b,lo,hi,da,db,h⟩)
    · exact ⟨x,lo,hi,a,b,da,db,Or.inl (by simpa only [Nat.one_mul] using h)⟩
    · exact ⟨x,lo,hi,a,b,da,db,Or.inr h⟩

theorem weighted_of_divisor {m n : ℕ} (hn : 0<n) (d : m∣n)
    (h : SierpinskiVaughan.weighted m) : SierpinskiVaughan.weighted n := by
  rcases weighted_iff_branches.mp h with h | h
  · exact weighted_iff_branches.mpr (Or.inl (first_of_divisor hn d h))
  · exact weighted_iff_branches.mpr (Or.inr (second_of_divisor hn d h))

/-- Offsets one, two, and three suffice for every odd prime outside the
remaining class. Both branches use the same first denominator. -/
theorem both_of_prime_residue {p : ℕ} (hp : p.Prime) (h2 : p≠2) (h5 : p≠5)
    (h1 : p%5≠1) : branch p 1 ∧ branch p p := by
  have hpos := hp.two_le
  have m2 : p%2≠0 := by
    intro z
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero z) with e | e <;> omega
  have m5 : p%5≠0 := by
    intro z
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero z) with e | e <;> omega
  let x := p/5+1
  have mx : p < 5*x ∧ 5*x ≤ 3*p := by dsimp [x]; omega
  have cases' : p%5=4 ∨ p%5=3 ∨ p%5=2 := by omega
  rcases cases' with four | three | two
  · have eqn : 5*x-p=1 := by dsimp [x]; omega
    exact ⟨⟨x,1,1,mx.1,mx.2,one_dvd _,one_dvd _,by simp [eqn]⟩,
      ⟨x,1,1,mx.1,mx.2,one_dvd _,one_dvd _,by simp [eqn]⟩⟩
  · have eqn : 5*x-p=2 := by dsimp [x]; omega
    exact ⟨⟨x,1,1,mx.1,mx.2,one_dvd _,one_dvd _,by rw [eqn]; decide⟩,
      ⟨x,1,1,mx.1,mx.2,one_dvd _,one_dvd _,by
        rw [eqn,Nat.mul_one]; exact ⟨p/2+1,by omega⟩⟩⟩
  · have eqn : 5*x-p=3 := by dsimp [x]; omega
    have even : 2∣x := ⟨x/2,by dsimp [x]; omega⟩
    refine ⟨⟨x,1,2,mx.1,mx.2,one_dvd _,even,by rw [eqn]; decide⟩,?_⟩
    have m3 : p%3≠0 := by
      intro z
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero z) with e | e <;> omega
    by_cases one : p%3=1
    · exact ⟨x,2,1,mx.1,mx.2,even,one_dvd _,by
        rw [eqn,Nat.mul_one]; exact ⟨p/3+1,by omega⟩⟩
    · exact ⟨x,1,1,mx.1,mx.2,one_dvd _,one_dvd _,by
        rw [eqn,Nat.mul_one]; exact ⟨p/3+1,by omega⟩⟩

private theorem five_power_or_prime {n : ℕ} (hn : 0<n) :
    (∃ e : ℕ, n=5^e) ∨ (∃ p : ℕ, p.Prime ∧ p∣n ∧ p≠5) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e1 : n=1
    · exact Or.inl ⟨0,by simpa using e1⟩
    obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd e1
    by_cases e5 : p=5
    · subst p
      obtain ⟨m,em⟩ := dp
      obtain (⟨e,eqn⟩|⟨q,hq,dq,neq⟩) := ih m (by omega) (by omega)
      · exact Or.inl ⟨e+1,by rw [em,eqn,pow_succ]; ring⟩
      · exact Or.inr ⟨q,hq,dq.trans ⟨5,by rw [em]; ring⟩,neq⟩
    · exact Or.inr ⟨p,hp,dp,e5⟩

private theorem two_five_or_prime {n : ℕ} (hn : 0<n) :
    (∃ a b : ℕ, n=2^a*5^b) ∨ (∃ p : ℕ, p.Prime ∧ p∣n ∧ p≠2 ∧ p≠5) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e1 : n=1
    · exact Or.inl ⟨0,0,by simpa using e1⟩
    obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd e1
    by_cases special : p=2 ∨ p=5
    · obtain ⟨m,em⟩ := dp
      have lt : m<n := by rcases special with h2|h5 <;> subst p <;> omega
      have pos : 0 < m := Nat.pos_of_dvd_of_pos ⟨p,by rw [em]; ring⟩ hn
      obtain (⟨a,b,eqn⟩|⟨q,hq,dq,q2,q5⟩) := ih m lt pos
      · rcases special with h2|h5
        · exact Or.inl ⟨a+1,b,by rw [em,h2,eqn,pow_succ]; ring⟩
        · exact Or.inl ⟨a,b+1,by rw [em,h5,eqn,pow_succ]; ring⟩
      · exact Or.inr ⟨q,hq,dq.trans ⟨p,by rw [em]; ring⟩,q2,q5⟩
    · exact Or.inr ⟨p,hp,dp,fun h => special (Or.inl h),fun h => special (Or.inr h)⟩

private theorem two_five_first {n a b : ℕ} (en : n=2^a*5^b)
    (exc : ¬(n=1 ∨ n=2 ∨ n=5 ∨ n=10)) : branch n 1 := by
  have pos : 0<n := by rw [en]; positivity
  by_cases la : 2≤a
  · have pow : (2:ℕ)^a=2^(a-2)*4 := calc
      (2:ℕ)^a = 2^((a-2)+2) := by congr 1 <;> omega
      _ = _ := by rw [pow_add]; norm_num
    have d : 4∣n := ⟨2^(a-2)*5^b,by rw [en,pow]; ring⟩
    exact first_of_divisor pos d (by exact ⟨1,1,1,by decide⟩)
  by_cases lb : 2≤b
  · have pow : (5:ℕ)^b=5^(b-2)*25 := calc
      (5:ℕ)^b = 5^((b-2)+2) := by congr 1 <;> omega
      _ = _ := by rw [pow_add]; norm_num
    have d : 25∣n := ⟨2^a*5^(b-2),by rw [en,pow]; ring⟩
    exact first_of_divisor pos d (by exact ⟨6,2,3,by decide⟩)
  have ca : a=0 ∨ a=1 := by omega
  have cb : b=0 ∨ b=1 := by omega
  rcases ca with c|c <;> rcases cb with d|d <;> subst a <;> subst b <;> norm_num at en <;> omega

def firstExceptions (n : ℕ) : Prop := n=1 ∨ n=2 ∨ n=5 ∨ n=10

theorem global_first_iff_prime_class :
    (∀ n : ℕ, 0<n → (branch n 1 ↔ ¬firstExceptions n)) ↔
      (∀ p : ℕ, p.Prime → p%5=1 → branch p 1) := by
  constructor
  · intro h p hp he
    have lower := hp.two_le
    apply (h p hp.pos).mpr
    rintro (h|h|h|h) <;> omega
  · intro h n hn
    refine ⟨fun b exc => first_small_obstructions exc b,?_⟩
    intro exc
    obtain (⟨a,b,eqn⟩|⟨p,hp,d,p2,p5⟩) := two_five_or_prime hn
    · exact two_five_first eqn exc
    · apply first_of_divisor hn d
      by_cases e : p%5=1
      · exact h p hp e
      · exact (both_of_prime_residue hp p2 p5 e).1

theorem global_second_iff_prime_class :
    (∀ n : ℕ, 0<n → (branch n n ↔ ¬∃ e : ℕ, n=5^e)) ↔
      (∀ p : ℕ, p.Prime → p%5=1 → branch p p) := by
  constructor
  · intro h p hp he
    have lower := hp.two_le
    apply (h p hp.pos).mpr
    rintro ⟨e,eqn⟩
    cases e with
    | zero => simp at eqn; omega
    | succ e =>
      have d : 5∣p := ⟨5^e,by rw [eqn,pow_succ]; ring⟩
      omega
  · intro h n hn
    refine ⟨?_,?_⟩
    · rintro hit ⟨e,eqn⟩
      rw [eqn] at hit
      exact no_second_five_power e hit
    · intro hpowers
      obtain (old|⟨p,hp,d,p5⟩) := five_power_or_prime hn
      · exact (hpowers old).elim
      · apply second_of_divisor hn d
        by_cases p2 : p=2
        · subst p; exact ⟨1,1,1,by decide⟩
        by_cases e : p%5=1
        · exact h p hp e
        · exact (both_of_prime_residue hp p2 p5 e).2

theorem global_either_iff_prime_class :
    (∀ n : ℕ, 0<n → (SierpinskiVaughan.weighted n ↔ n≠1 ∧ n≠5)) ↔
      (∀ p : ℕ, p.Prime → p%5=1 → SierpinskiVaughan.weighted p) := by
  constructor
  · intro h p hp he
    apply (h p hp.pos).mpr
    exact ⟨hp.ne_one,by omega⟩
  · intro h n hn
    constructor
    · intro wt
      rcases weighted_iff_branches.mp wt with fa|se
      · exact ⟨fun eqn => first_small_obstructions (Or.inl eqn) fa,
          fun eqn => first_small_obstructions (Or.inr (Or.inr (Or.inl eqn))) fa⟩
      · constructor
        · intro eqn
          have bad := no_second_five_power 0
          simp only [pow_zero] at bad
          exact bad (eqn ▸ se)
        · intro eqn
          have bad := no_second_five_power 1
          simp only [pow_one] at bad
          exact bad (eqn ▸ se)
    · rintro ⟨n1,n5⟩
      obtain (⟨e,eqn⟩|⟨p,hp,d,p5⟩) := five_power_or_prime hn
      · apply weighted_iff_branches.mpr
        apply Or.inl
        rw [eqn]
        apply (first_five_power_iff e).mpr
        by_contra! lt
        have cases' : e=0 ∨ e=1 := by omega
        rcases cases' with z | z <;> simp_all
      · apply weighted_of_divisor hn d
        by_cases p2 : p=2
        · subst p
          exact weighted_iff_branches.mpr (Or.inr ⟨1,1,1,by decide⟩)
        by_cases e : p%5=1
        · exact h p hp e
        · exact weighted_iff_branches.mpr (Or.inl (both_of_prime_residue hp p2 p5 e).1)

end SierpinskiNormalForms
