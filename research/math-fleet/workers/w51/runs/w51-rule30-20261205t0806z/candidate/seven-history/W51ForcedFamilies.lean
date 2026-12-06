import W51ForcedArithmeticLines

/-! Uniform bounds for the union of the R2 avoidance sets of a finite
family of drivers. The union can have overlaps, so the exact counts for
each driver supply a weighted upper bound. -/
namespace W51.ForcedFamilies

open W51.ForcedArithmeticLines W51.ForcedPacked

structure Driver (L : Nat) where
  w : Nat → Bool
  p : Nat
  positive : 0<p
  within : p≤L
  periodic : ∀ t, w (t+p)=w t
  nonwhite : ∃ t, w t=true

def remains {L : Nat} : List (Driver L) → Nat → Nat → Nat → Bool
  | [],_,_,_ => false
  | d::ds,n,e,h => keep d.w n e h || remains ds n e h

def budget {L : Nat} : List (Driver L) → Nat → Nat → Nat
  | [],_,_ => 0
  | d::ds,e,h => 2^(whitesOn d.w e h)+budget ds e h

def count {L : Nat} (ds : List (Driver L)) (a e m h : Nat) :=
  total (fun i => (remains ds (a+(2^e*m)*i) e h).toNat) (2^h)

private theorem union_le (f g : Nat → Bool) (n : Nat) :
    total (fun i => (f i || g i).toNat) n≤
    total (fun i => (f i).toNat) n+total (fun i => (g i).toNat) n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [total]
    cases f n <;> cases g n <;> simp_all [Bool.toNat] <;> omega

private theorem zero_total (k : Nat) : total (fun _ => 0) k=0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [total,ih]

/-- Sum of the exact per-driver avoidance counts bounds the population
of seeds with any surviving driver in this translated block. -/
theorem weighted {L : Nat} (ds : List (Driver L)) (a e m h : Nat) (odd : m%2=1) :
    count ds a e m h≤budget ds e h := by
  induction ds with
  | nil =>
    change total (fun _ => 0) (2^h)≤0
    rw [zero_total]
  | cons d ds ih =>
    have bound := union_le (fun i => keep d.w (a+(2^e*m)*i) e h)
      (fun i => remains ds (a+(2^e*m)*i) e h) (2^h)
    rw [exact_interval d.w a e m h odd] at bound
    exact Nat.le_trans bound (Nat.add_le_add_left ih _)

private theorem budget_scale {L : Nat} (ds : List (Driver L)) (e k : Nat) :
    2^k*budget ds e (k*L)≤ds.length*2^(k*L) := by
  induction ds with
  | nil => simp [budget]
  | cons d ds ih =>
    have bound := uniform_fraction d.w d.p 0 e 1 (k*L) d.positive d.periodic d.nonwhite (by decide)
    rw [exact_interval d.w 0 e 1 (k*L) (by decide)] at bound
    have periods : k≤(k*L)/d.p :=
      (Nat.le_div_iff_mul_le d.positive).mpr (Nat.mul_le_mul_left k d.within)
    have bitBound : 2^k≤(2:Nat)^((k*L)/d.p) := Nat.pow_le_pow_of_le (by decide) periods
    have one := Nat.le_trans (Nat.mul_le_mul_right (2^(whitesOn d.w e (k*L))) bitBound) bound
    change 2^k*(2^(whitesOn d.w e (k*L))+budget ds e (k*L))≤(ds.length+1)*2^(k*L)
    rw [Nat.mul_add,Nat.succ_mul,Nat.add_comm (ds.length*2^(k*L))]
    exact Nat.add_le_add one ih

/-- At most |ds| / 2^k of the block can avoid all physical witnesses
for at least one member of ds. For a fixed finite family, its union of
globally exceptional seeds has upper Banach density zero along every
positive integer stride. -/
theorem fraction {L : Nat} (ds : List (Driver L)) (a e m k : Nat) (odd : m%2=1) :
    2^k*count ds a e m (k*L)≤ds.length*2^(k*L) :=
  Nat.le_trans (Nat.mul_le_mul_left _ (weighted ds a e m (k*L) odd)) (budget_scale ds e k)

private theorem full (f : Nat → Bool) (M : Nat) (all : ∀ j, j<M → f j=true) :
    total (fun j => (f j).toNat) M=M := by
  induction M with
  | zero => rfl
  | succ M ih =>
    rw [total,ih (fun j hj => all j (by omega)),all M (by omega)] <;> rfl

private theorem member {L : Nat} (ds : List (Driver L)) (d : Driver L) (inside : d∈ds)
    (n e h : Nat) (survives : remains ds n e h=false) : keep d.w n e h=false := by
  induction ds with
  | nil => cases inside
  | cons v vs ih =>
    have pair := Bool.or_eq_false_iff.mp survives
    rcases List.mem_cons.mp inside with eq | later
    · subst d; exact pair.1
    · exact ih later pair.2

/-- If 2^k exceeds the number of drivers, one common seed in the
translated block supplies a witness for every driver by age e+k*L-1. -/
theorem common_before {L : Nat} (ds : List (Driver L)) (a e m k : Nat) (odd : m%2=1)
    (enough : ds.length<2^k) :
    ∃ i, i<2^(k*L) ∧ ∀ d ∈ ds, ∃ t, e≤t ∧ t<e+k*L ∧
      d.w t=true ∧ cells d.w (a+(2^e*m)*i) t 0=d.w (t+1) := by
  classical
  obtain ⟨i,small,done⟩ : ∃ i, i<2^(k*L) ∧ remains ds (a+(2^e*m)*i) e (k*L)=false := by
    apply Classical.byContradiction
    intro none
    have all (j : Nat) (hj : j<2^(k*L)) : remains ds (a+(2^e*m)*j) e (k*L)=true := by
      cases eq : remains ds (a+(2^e*m)*j) e (k*L) with
      | true => rfl
      | false => exact False.elim (none ⟨j,hj,eq⟩)
    have bad := fraction ds a e m k odd
    unfold count at bad
    rw [full _ _ all] at bad
    exact (Nat.not_lt_of_ge bad) (Nat.mul_lt_mul_of_pos_right enough (Nat.two_pow_pos _))
  refine ⟨i,small,?_⟩
  intro d included
  have miss := member ds d included _ _ _ done
  apply Classical.byContradiction
  intro no
  have all := (keep_true_iff d.w _ e (k*L)).mpr
    (fun t lo hi active same => no ⟨t,lo,hi,active,same⟩)
  rw [miss] at all
  cases all

#print axioms weighted
#print axioms fraction
#print axioms common_before
end W51.ForcedFamilies
