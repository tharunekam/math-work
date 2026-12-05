import SubsetIncrements

/-! The same old cover must miss both reflected sets of prefix sums. -/
namespace WheelSubset
open WheelAdmissible WheelBoundary

def reflectRows (a : ℕ → ℕ) (N p : ℕ) := N+1+(p-1)*a p

theorem reflect_cancel (a : ℕ → ℕ) (N p : ℕ) (hp : 0<p) :
    reflectRows a N p+a p ≡ N+1 [MOD p] := by
  have eq : (p-1)*a p+a p = p*a p := by
    rw [← Nat.succ_mul, show (p-1).succ=p by omega]
  unfold reflectRows
  rw [Nat.add_assoc,eq]
  change (N+1+p*a p)%p=(N+1)%p
  rw [Nat.add_mod]
  simp

theorem reflect_cover {a : ℕ → ℕ} {N x : ℕ} (h : CoversWith a x N) :
    CoversWith (reflectRows a N) x N := by
  intro n hn
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hn
  let u := N+1-n
  have un : u+n=N+1 := by dsimp [u]; omega
  obtain ⟨p,px,hp,hit⟩ := h u (Finset.mem_Icc.mpr ⟨by dsimp [u]; omega,by dsimp [u]; omega⟩)
  refine ⟨p,px,hp,Nat.ModEq.add_right_cancel' (a p) ?_⟩
  have one : n+a p ≡ n+u [MOD p] := hit.symm.add_left n
  rw [show n+u=N+1 by omega] at one
  exact one.trans (reflect_cancel a N p hp.pos).symm

theorem two_prefixes_miss {a : ℕ → ℕ} {x z N : ℕ} {P : Finset ℕ} (xs ys : List ℕ)
    (xz : x≤z) (old : CoversWith a x N) (room : xs.sum+ys.sum≤P.card)
    (fresh : ∀ p ∈ P, x<p ∧ p≤z ∧ p.Prime)
    (hx : ∀ m ∈ xs, m+1≤x) (hy : ∀ m ∈ ys, m+1≤x)
    (tight : Erdos687.Y z=N+width xs+width ys)
    {p : ℕ} (px : p≤x) (hp : p.Prime) :
    (¬ width xs+a p ≡ 0 [MOD p]) ∧ (¬ N+1+width xs ≡ a p [MOD p]) := by
  constructor
  · intro bad
    apply tight_prefix_unhit xs ys xz (reflect_cover old) room fresh hx hy tight
    refine ⟨p,px,hp,Nat.ModEq.add_right_cancel' (a p) ?_⟩
    have prem : N+1+(width xs+a p) ≡ N+1+0 [MOD p] := bad.add_left (N+1)
    rw [Nat.add_zero] at prem
    have align : (N+width xs+1)+a p=N+1+(width xs+a p) := by omega
    rw [align]
    exact prem.trans (reflect_cancel a N p hp.pos).symm
  · intro bad
    apply tight_prefix_unhit xs ys xz old room fresh hx hy tight
    refine ⟨p,px,hp,?_⟩
    rwa [show N+width xs+1=N+1+width xs by omega]

theorem width_eq_sum (xs : List ℕ) :
    width xs = (xs.map (fun m => minDiameter (m+1))).sum := by
  induction xs with
  | nil => rfl
  | cons m ms ih => simp [width,ih]

theorem perm_width {xs ys zs : List ℕ} (h : (xs++ys).Perm zs) :
    width xs+width ys=width zs := by
  have same := (h.map (fun m => minDiameter (m+1))).sum_eq
  simpa only [List.map_append,List.sum_append,← width_eq_sum] using same

/-- Any split of any reordering of the stated prime quotas gives two mandatory
misses for the very same maximizing old assignment. -/
theorem canonical_all_splits {x z : ℕ} {P : Finset ℕ} (ms : List ℕ)
    (xz : x≤z) (room : ms.sum≤P.card) (fresh : ∀ p ∈ P, x<p ∧ p≤z ∧ p.Prime)
    (small : ∀ m ∈ ms, m+1≤x) (tight : Erdos687.Y z=Erdos687.Y x+width ms) :
    ∃ a : ℕ → ℕ, CoversWith a x (Erdos687.Y x) ∧
      ∀ xs ys : List ℕ, (xs++ys).Perm ms → ∀ p ≤ x, p.Prime →
        (¬ width xs+a p ≡ 0 [MOD p]) ∧
        (¬ Erdos687.Y x+1+width xs ≡ a p [MOD p]) := by
  obtain ⟨a,old⟩ := canonical_attainment x
  refine ⟨a,old,?_⟩
  intro xs ys perm p px hp
  have sum := perm.sum_eq
  rw [List.sum_append] at sum
  have ww := perm_width perm
  apply two_prefixes_miss xs ys xz old (by omega) fresh _ _ (by omega) px hp
  · intro m hm
    exact small m (perm.mem_iff.mp (List.mem_append_left ys hm))
  · intro m hm
    exact small m (perm.mem_iff.mp (List.mem_append_right xs hm))

/-- The subset sums obtained by admitting or omitting the genuine final width plus one
all omit one common residue at each old prime. A split permutation records a subset. -/
theorem augmented_subset_sums {x z : ℕ} {P : Finset ℕ} (ms : List ℕ)
    (xz : x≤z) (room : ms.sum≤P.card) (fresh : ∀ p ∈ P, x<p ∧ p≤z ∧ p.Prime)
    (small : ∀ m ∈ ms, m+1≤x) (tight : Erdos687.Y z=Erdos687.Y x+width ms) :
    ∀ p ≤ x, p.Prime → ∃ c : ℕ, c<p ∧ ∀ xs ys : List ℕ, (xs++ys).Perm ms →
        (¬ width xs ≡ c [MOD p]) ∧ (¬ width xs+Erdos687.Y z+1 ≡ c [MOD p]) := by
  obtain ⟨a,_,miss⟩ := canonical_all_splits ms xz room fresh small tight
  intro p px hp
  let t := width ms
  refine ⟨(a p+t)%p,Nat.mod_lt _ hp.pos,?_⟩
  intro xs ys perm
  have ww : width xs+width ys=t := perm_width perm
  have swap : (ys++xs).Perm (xs++ys) := List.perm_append_comm
  have left := (miss ys xs (swap.trans perm) p px hp).1
  have right := (miss xs ys perm p px hp).2
  constructor
  · intro bad
    have base := bad.trans (Nat.mod_modEq (a p+t) p)
    have add := base.add_right (width ys)
    rw [ww,show a p+t+width ys=(width ys+a p)+t by omega] at add
    apply left
    apply Nat.ModEq.add_right_cancel' t
    simpa only [Nat.zero_add] using add.symm
  · intro bad
    have base := bad.trans (Nat.mod_modEq (a p+t) p)
    apply right
    apply Nat.ModEq.add_right_cancel' t
    have eq : Erdos687.Y x+1+width xs+t=width xs+Erdos687.Y z+1 := by
      change Erdos687.Y x+1+width xs+width ms=_
      omega
    rwa [eq]

#print axioms reflect_cancel
#print axioms reflect_cover
#print axioms two_prefixes_miss
#print axioms width_eq_sum
#print axioms perm_width
#print axioms canonical_all_splits
#print axioms augmented_subset_sums
end WheelSubset
