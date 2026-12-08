import Force8191Forest

namespace Force8191ForestSupport

open Force8191Forest

def isLeaf (V : List Nat) (p : Nat) : Bool := V.all fun q => decide (¬ q ∣ p+1)
def leaves (V : List Nat) := V.filter (isLeaf V)
def denominator (V : List Nat) := (V.map (fun p => p-1)).prod
def special (q : Nat) := decide (q = 41983 ∨ q = 131071 ∨ q = 166783)
def coefficient (q : Nat) : Nat := if q = 41983 ∨ q = 131071 ∨ q = 166783 then 4 else 6

theorem mem_leaves {V : List Nat} {p : Nat} :
    p ∈ leaves V ↔ p ∈ V ∧ ∀ q ∈ V, ¬ q ∣ p+1 := by
  simp only [leaves, List.mem_filter, isLeaf, List.all_eq_true, decide_eq_true_eq]

theorem leaves_nodup {V : List Nat} (nd : V.Nodup) : (leaves V).Nodup :=
  nd.sublist (List.filter_sublist ..)

theorem denominator_exact (V : List Nat) {p : Nat} (hp : p ∈ V) :
    (p-1)*(denominator V/(p-1)) = denominator V := by
  apply Nat.mul_div_cancel'
  induction V with
  | nil => simp at hp
  | cons q qs ih =>
    obtain h | h := List.mem_cons.mp hp
    · subst q
      exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih h) (Nat.dvd_mul_left ..)

theorem denominator_pos (V : List Nat) (h : ∀ p ∈ V, 1 < p) : 0 < denominator V := by
  induction V with
  | nil => exact Nat.zero_lt_one
  | cons p ps ih =>
    have hh := h p (List.mem_cons_self ..)
    change 0 < (p-1)*denominator ps
    exact Nat.mul_pos (by omega : 0 < p-1) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

private noncomputable def child (V : List Nat) (p : Nat) : Nat := by
  classical
  exact if h : ∃ q ∈ V, q ∣ p+1 then Classical.choose h else 0

private theorem child_spec (V : List Nat) (p : Nat) (h : ¬isLeaf V p = true) :
    child V p ∈ V ∧ child V p ∣ p+1 := by
  classical
  have ex : ∃ q ∈ V, q ∣ p+1 := by
    by_cases hh : ∃ q ∈ V, q ∣ p+1
    · exact hh
    · apply False.elim ∘ h
      simp only [isLeaf, List.all_eq_true, decide_eq_true_eq]
      exact fun q hq hd => hh ⟨q,hq,hd⟩
  simpa only [child, dif_pos ex] using Classical.choose_spec ex

private theorem map_inj_nodup (f : Nat → Nat) (xs : List Nat) (nd : xs.Nodup)
    (hinj : ∀ p ∈ xs, ∀ r ∈ xs, f p = f r → p=r) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons p xs ih =>
    obtain ⟨noP, nd'⟩ := List.nodup_cons.mp nd
    apply List.nodup_cons.mpr
    constructor
    · intro hp
      obtain ⟨q,hq,he⟩ := List.mem_map.mp hp
      have eq := hinj q (List.mem_cons_of_mem _ hq) p (List.mem_cons_self ..) he
      exact noP (eq ▸ hq)
    · exact ih nd' (fun q hq r hr => hinj q (List.mem_cons_of_mem _ hq) r (List.mem_cons_of_mem _ hr))

private theorem triple_total (w : Nat → Nat) (xs : List Nat) :
    total (fun p => 3*w p) xs = 3*total w xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    change 3*w p + total (fun p => 3*w p) ps = 3*(w p + total w ps)
    rw [ih, Nat.mul_add]

private theorem total_perm {xs ys : List Nat} (f : Nat → Nat) (h : xs.Perm ys) :
    total f xs = total f ys := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (f a + ·) ih
  | swap x y zs => simp [total, Nat.add_left_comm]
  | trans _ _ hh hk => exact hh.trans hk

/-- For the three discounted bases, neither doubled nor quadrupled
successors are prime. The witnesses are 5 or 11 for the first kind and 3
for the second. -/
private theorem no_short {p q k : Nat} (prime : ∀ a, 1<a → a<p → p%a≠0)
    (hh : special q = true) (hk : k=2 ∨ k=4) : p+1 ≠ k*q := by
  intro he
  simp only [special, decide_eq_true_eq] at hh
  rcases hk with rfl | rfl <;> rcases hh with rfl | rfl | rfl
  · have eq : p = 83965 := by omega
    subst p; exact prime 5 (by decide) (by decide) (by decide)
  · have eq : p = 262141 := by omega
    subst p; exact prime 11 (by decide) (by decide) (by decide)
  · have eq : p = 333565 := by omega
    subst p; exact prime 5 (by decide) (by decide) (by decide)
  · have eq : p = 167931 := by omega
    subst p; exact prime 3 (by decide) (by decide) (by decide)
  · have eq : p = 524283 := by omega
    subst p; exact prime 3 (by decide) (by decide) (by decide)
  · have eq : p = 667131 := by omega
    subst p; exact prime 3 (by decide) (by decide) (by decide)

/-- A prime successor above two must use an even quotient; excluding the
two smallest quotients forces expansion by at least six. -/
theorem strong_edge {p q : Nat} (hp : 2<p) (prime : ∀ a, 1<a → a<p → p%a≠0)
    (hd : q ∣ p+1) (hh : special q = true) : 6*(q-1) ≤ p-1 := by
  have neq2 := no_short prime hh (Or.inl rfl : 2=2 ∨ 2=4)
  have neq4 := no_short prime hh (Or.inr rfl : 4=2 ∨ 4=4)
  have qo : q%2=1 := by
    simp only [special, decide_eq_true_eq] at hh
    rcases hh with rfl | rfl | rfl <;> decide
  have po := prime 2 (by decide) hp
  obtain ⟨t, ht⟩ := hd
  have te : t%2=0 := by
    have hzero : (p+1)%2=0 := by omega
    rw [ht, Nat.mul_mod, qo, Nat.one_mul, Nat.mod_mod] at hzero
    exact hzero
  have t0 : t ≠ 0 := by intro eq; simp [eq] at ht
  have t2 : t ≠ 2 := by intro eq; apply neq2; simpa [eq, Nat.mul_comm] using ht
  have t4 : t ≠ 4 := by intro eq; apply neq4; simpa [eq, Nat.mul_comm] using ht
  have six : 6≤t := by omega
  have hq : 6*q ≤ p+1 := by rw [ht, Nat.mul_comm 6]; exact Nat.mul_le_mul_left _ six
  omega

/-- A finite support with the registered unique-supplier condition. Its
reciprocal bound involves the actual leaf list only. -/
theorem support_bound (V : List Nat) (nd : V.Nodup) (large : ∀ p ∈ V, 1 < p)
    (unique : ∀ q ∈ V, ∀ p ∈ V, ∀ r ∈ V, q ∣ p+1 → q ∣ r+1 → p=r)
    (step : ∀ p ∈ V, ∀ q ∈ V, q ∣ p+1 → 2*(q-1) ≤ p-1)
    (strong : ∀ p ∈ V, ∀ q ∈ V, q ∣ p+1 → special q = true → 6*(q-1) ≤ p-1) :
    3*(V.map (fun p => denominator V/(p-1))).sum ≤
      ((leaves V).map (fun p => coefficient p*(denominator V/(p-1)))).sum := by
  let R := V.filter (fun x => !(isLeaf V x))
  let w := fun p => denominator V/(p-1)
  have perm : (leaves V ++ R).Perm V := List.filter_append_perm .. 
  have get (p : Nat) (hp : p ∈ R) : child V p ∈ V ∧ child V p ∣ p+1 :=
    child_spec V p (by simpa using (List.mem_filter.mp hp).2)
  have incl (p : Nat) (hp : p ∈ R) : p ∈ V := (List.mem_filter.mp hp).1
  have rn : R.Nodup := nd.sublist (List.filter_sublist ..)
  have inj : (R.map (child V)).Nodup := map_inj_nodup _ _ rn (by
    intro p hp r hr eq
    have pp := get p hp
    have rr := get r hr
    exact unique (child V p) pp.1 p (incl p hp) r (incl r hr) pp.2 (eq ▸ rr.2))
  have ans := reciprocal_charge (leaves V) R (child V) w special (denominator V)
    (fun p hp => denominator_exact V (perm.mem_iff.mp hp))
    (fun p hp => large _ (get p hp).1)
    (fun p hp => perm.mem_iff.mpr (get p hp).1) inj
    (fun p hp => step p (incl p hp) _ (get p hp).1 (get p hp).2)
    (fun p hp => strong p (incl p hp) _ (get p hp).1 (get p hp).2)
  rw [triple_total, total_perm w perm] at ans
  have coeffEq (q : Nat) : seedBudget special w q = coefficient q*w q := by
    by_cases eq : q = 41983 ∨ q = 131071 ∨ q = 166783 <;>
      simp [seedBudget, coefficient, special, eq]
  rw [show seedBudget special w = (fun q => coefficient q*w q) from funext coeffEq] at ans
  exact ans

end Force8191ForestSupport
