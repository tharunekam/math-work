import lemmas.SunThreeColumnsA639

/-!
# Counting distinct fixed-input residuals across the uniform Sun columns

The extra predicate P is arbitrary. In the prime-order application it states
that no listed inert prime divides the residual. The per-column witness
hypothesis is explicit; constructing those witnesses belongs to the sieve.

Earlier offset-injection and parity-window results establish the general
method. For this exact nine-column window, injectivity already follows by
reducing the residual modulo 27, the same modulus as the column test.
There is no disjointness premise on the per-column residual lists.

Original sieve argument: sess-20261208-1450-91c7b2.
Uniform-column and aggregation formalization: sess-20261210-0037-a639.
-/

namespace SunColumnResidualsA639

open SunThreeColumnsA639

/-- Combine independent column witnesses by mapping each through its residual
function. Injectivity is required only on the declared admissible pairs. -/
theorem combine_columns (ds : List Nat) (R : Nat) (Good : Nat → Nat → Prop)
    (value : Nat → Nat → Nat) (hds : ds.Nodup)
    (hcols : ∀ d ∈ ds, ∃ bs : List Nat, bs.Nodup ∧ R ≤ bs.length ∧
      ∀ b ∈ bs, Good d b)
    (hinj : ∀ d ∈ ds, ∀ b, Good d b → ∀ e ∈ ds, ∀ c, Good e c →
      value d b = value e c → d = e ∧ b = c) :
    ∃ rs : List Nat, rs.Nodup ∧ ds.length * R ≤ rs.length ∧
      ∀ r ∈ rs, ∃ d ∈ ds, ∃ b, Good d b ∧ value d b = r := by
  induction ds with
  | nil => exact ⟨[], List.nodup_nil, by simp, by simp⟩
  | cons d ds ih =>
    obtain ⟨hnew, htail⟩ := List.nodup_cons.mp hds
    have liftMem : ∀ e ∈ ds, e ∈ d :: ds := fun _ he => List.mem_cons_of_mem d he
    obtain ⟨bs, hbs, hsize, hgood⟩ := hcols d List.mem_cons_self
    obtain ⟨rs, hrs, hlower, hsource⟩ := ih htail
      (fun e he => hcols e (liftMem e he))
      (fun e he b hb f hf => hinj e (liftMem e he) b hb f (liftMem f hf))
    refine ⟨bs.map (value d) ++ rs, ?_, ?_, ?_⟩
    · refine List.nodup_append.mpr ⟨?_, hrs, ?_⟩
      · apply List.nodup_iff_pairwise_ne.mpr
        apply List.pairwise_map.mpr
        refine List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.mp hbs)
        intro b c hb hc different eqn
        exact different (hinj d List.mem_cons_self b (hgood b hb)
          d List.mem_cons_self c (hgood c hc) eqn).2
      · intro r hr s hs eqn
        obtain ⟨b, hb, hval⟩ := List.mem_map.mp hr
        obtain ⟨e, he, c, hc, hother⟩ := hsource s hs
        have same := (hinj d List.mem_cons_self b (hgood b hb)
          e (liftMem e he) c hc (hval.trans (eqn.trans hother.symm))).1
        exact hnew (same.symm ▸ he)
    · rw [List.length_append, List.length_map, List.length_cons, Nat.add_mul, Nat.one_mul,
        Nat.add_comm (ds.length * R) R]
      exact Nat.add_le_add hsize hlower
    · intro r hr
      rcases List.mem_append.mp hr with h | h
      · obtain ⟨b, hb, hval⟩ := List.mem_map.mp h
        exact ⟨d, List.mem_cons_self, b, hgood b hb, hval⟩
      · obtain ⟨e, he, c, hc, hval⟩ := hsource r h
        exact ⟨e, liftMem e he, c, hc, hval⟩

/-- The first exponent is shifted by two; the second exponent is the column. -/
def residual (n α β d b : Nat) : Nat :=
  n - α * 9 ^ (b + 2) - β * 25 ^ d

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem residue_separates (β : Nat) (hβ : β = 1 ∨ β = 4) :
    ∀ t : Fin 27, ∀ d e : Fin 9,
      residue t.val β d.val = residue t.val β e.val → d.val = e.val := by
  rcases hβ with rfl | rfl <;> decide +kernel

private theorem residual_class {n α β d b : Nat}
    (h : 0 < residual n α β d b) :
    residual n α β d b % 27 = residue (n % 27) β d := by
  unfold residual at h ⊢
  rw [Nat.sub_sub] at h ⊢
  exact residual_mod n α β (b + 2) d (by omega) (by omega)

/-- Equality of positive residuals first recovers the column modulo 27,
then the first exponent by injectivity of powers of nine. -/
theorem residual_injective {n α β d e b c : Nat}
    (hα : α = 1 ∨ α = 4) (hβ : β = 1 ∨ β = 4)
    (hd : d < 9) (he : e < 9)
    (hb : 0 < residual n α β d b) (hc : 0 < residual n α β e c)
    (h : residual n α β d b = residual n α β e c) : d = e ∧ b = c := by
  have hmod : residue (n % 27) β d = residue (n % 27) β e := by
    rw [← residual_class hb, ← residual_class hc, h]
  have de : d = e := residue_separates β hβ
    ⟨n % 27, Nat.mod_lt _ (by decide)⟩ ⟨d, hd⟩ ⟨e, he⟩ hmod
  subst e
  unfold residual at hb hc h
  have hpow : 9 ^ (b + 2) = 9 ^ (c + 2) := by
    rcases hα with rfl | rfl <;> omega
  have exp := (Nat.pow_right_inj (by decide : 1 < 9)).mp hpow
  exact ⟨rfl, by omega⟩

/-- The exact per-column contract with a general predicate on the residual. -/
def HasColumn (P : Nat → Prop) (n M R α β d : Nat) : Prop :=
  ∃ bs : List Nat, bs.Nodup ∧ R ≤ bs.length ∧ ∀ b ∈ bs,
    b < M ∧ 0 < residual n α β d b ∧ P (residual n α β d b)

/-- Combine the columns into at least 2R or 9R distinct positive residuals.
Each output includes a feasible original offset, prime-three safety and P. -/
theorem distinct_residuals {n M R α β : Nat} (P : Nat → Prop)
    (hα : α = 1 ∨ α = 4) (hβ : β = 1 ∨ β = 4)
    (inputs : ∀ d ∈ columns n β, HasColumn P n M R α β d) :
    ∃ rs : List Nat, rs.Nodup ∧ (if n % 3 = 1 then 2 else 9) * R ≤ rs.length ∧
      ∀ r ∈ rs, 0 < r ∧ (¬ 3 ∣ r ∨ (9 ∣ r ∧ ¬ 27 ∣ r)) ∧ P r ∧
        ∃ b d : Nat, b < M ∧ d < 9 ∧
          n = r + α * 9 ^ (b + 2) + β * 25 ^ d := by
  let Good := fun d b => b < M ∧ 0 < residual n α β d b ∧ P (residual n α β d b)
  have inj : ∀ d ∈ columns n β, ∀ b, Good d b →
      ∀ e ∈ columns n β, ∀ c, Good e c →
        residual n α β d b = residual n α β e c → d = e ∧ b = c := by
    intro d hd b hb e he c hc heq
    exact residual_injective hα hβ (column_lt hd) (column_lt he) hb.2.1 hc.2.1 heq
  obtain ⟨rs, hnd, hlen, hall⟩ := combine_columns (columns n β) R Good
    (residual n α β) (columns_nodup n β) inputs inj
  rw [columns_length n β hβ] at hlen
  refine ⟨rs, hnd, hlen, ?_⟩
  intro r hr
  obtain ⟨d, hd, b, hb, rfl⟩ := hall r hr
  have pos := hb.2.1
  have fit : α * 9 ^ (b + 2) + β * 25 ^ d ≤ n := by
    unfold residual at pos
    omega
  have safe := column_safe hd α (b + 2) (by omega) fit
  refine ⟨pos, ?_, hb.2.2, b, d, hb.1, column_lt hd, ?_⟩
  · simpa only [residual, Nat.sub_sub] using safe
  · unfold residual
    omega

private theorem offset_fits {n M α β d : Nat}
    (hM : 11 ≤ M) (hsize : 8 * 9 ^ (M + 1) < n)
    (hα : α = 1 ∨ α = 4) (hβ : β = 1 ∨ β = 4) (hd : d < 9) :
    α * 9 ^ (M + 1) + β * 25 ^ d < n := by
  have bound : 25 ^ d ≤ 9 ^ (M + 1) := by
    calc
      25 ^ d ≤ 25 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ 9 ^ 12 := by decide
      _ ≤ 9 ^ (M + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have sum : α + β ≤ 8 := by omega
  have h := Nat.add_le_add (Nat.le_refl (α * 9 ^ (M + 1))) (Nat.mul_le_mul_left β bound)
  rw [← Nat.add_mul] at h
  exact Nat.lt_of_le_of_lt (Nat.le_trans h (Nat.mul_le_mul_right _ sum)) hsize

private theorem residual_parity {r n α β b d : Nat}
    (he : n = r + α * 9 ^ (b + 2) + β * 25 ^ d) :
    (r + α + β) % 4 = n % 4 := by
  have h9 : 9 ^ (b + 2) % 4 = 1 := by
    rw [Nat.pow_mod, show 9 % 4 = 1 by decide, Nat.one_pow]
  have h25 : 25 ^ d % 4 = 1 := by
    rw [Nat.pow_mod, show 25 % 4 = 1 by decide, Nat.one_pow]
  have hα : (α * 9 ^ (b + 2)) % 4 = α % 4 := by
    rw [Nat.mul_mod, h9, Nat.mul_one, Nat.mod_mod]
  have hβ : (β * 25 ^ d) % 4 = β % 4 := by
    rw [Nat.mul_mod, h25, Nat.mul_one, Nat.mod_mod]
  omega

/-- At the original large-input threshold, choose a single parity shape
and return a list of distinct positive residuals congruent to one modulo four.
The only sieve hypothesis is the per-column contract at a feasible endpoint. -/
theorem parity_residuals {n M R : Nat} (P : Nat → Prop)
    (hM : 11 ≤ M) (h4 : n % 4 ≠ 0) (hsize : 8 * 9 ^ (M + 1) < n)
    (inputs : ∀ α β d : Nat, (α = 1 ∨ α = 4) → (β = 1 ∨ β = 4) → d < 9 →
      α * 9 ^ (M + 1) + β * 25 ^ d < n → HasColumn P n M R α β d) :
    ∃ a c : Nat, a ≤ 1 ∧ c ≤ 1 ∧ ∃ rs : List Nat,
      rs.Nodup ∧ (if n % 3 = 1 then 2 else 9) * R ≤ rs.length ∧
      ∀ r ∈ rs, 0 < r ∧ r % 4 = 1 ∧ (¬ 3 ∣ r ∨ (9 ∣ r ∧ ¬ 27 ∣ r)) ∧ P r ∧
        ∃ b d : Nat, b < M ∧ d < 9 ∧
          n = r + 4 ^ a * 9 ^ (b + 2) + 4 ^ c * 25 ^ d := by
  have dispatch (a c : Nat)
      (hα : 4 ^ a = 1 ∨ 4 ^ a = 4) (hβ : 4 ^ c = 1 ∨ 4 ^ c = 4)
      (shape : ∀ r : Nat, (r + 4 ^ a + 4 ^ c) % 4 = n % 4 → r % 4 = 1) :
      ∃ rs : List Nat, rs.Nodup ∧ (if n % 3 = 1 then 2 else 9) * R ≤ rs.length ∧
        ∀ r ∈ rs, 0 < r ∧ r % 4 = 1 ∧ (¬ 3 ∣ r ∨ (9 ∣ r ∧ ¬ 27 ∣ r)) ∧ P r ∧
          ∃ b d : Nat, b < M ∧ d < 9 ∧
            n = r + 4 ^ a * 9 ^ (b + 2) + 4 ^ c * 25 ^ d := by
    obtain ⟨rs, hnd, hlen, hall⟩ := distinct_residuals (n := n) (M := M) (R := R)
      P hα hβ (fun d hd => inputs _ _ _ hα hβ (column_lt hd)
        (offset_fits hM hsize hα hβ (column_lt hd)))
    refine ⟨rs, hnd, hlen, ?_⟩
    intro r hr
    obtain ⟨hp, hs, hP, b, d, hb, hd, he⟩ := hall r hr
    exact ⟨hp, shape r (residual_parity he), hs, hP, b, d, hb, hd, he⟩
  have classes : n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases classes with h | h | h
  · refine ⟨1, 1, by decide, by decide, dispatch 1 1 (by decide) (by decide) ?_⟩
    intro r hr
    change (r + 4 + 4) % 4 = n % 4 at hr
    omega
  · refine ⟨1, 0, by decide, by decide, dispatch 1 0 (by decide) (by decide) ?_⟩
    intro r hr
    change (r + 4 + 1) % 4 = n % 4 at hr
    omega
  · refine ⟨0, 0, by decide, by decide, dispatch 0 0 (by decide) (by decide) ?_⟩
    intro r hr
    change (r + 1 + 1) % 4 = n % 4 at hr
    omega

end SunColumnResidualsA639
