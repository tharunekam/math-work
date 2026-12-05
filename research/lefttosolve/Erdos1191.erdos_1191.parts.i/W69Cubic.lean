import W69Projection
import FormalConjecturesUtil

/-! # A three-parameter ternary Sidon set with cubic digit-language growth -/

namespace W69Cubic

private def value : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => f 0 + 3 * value n (fun k => f (k + 1))

private theorem value_zero (n : ℕ) : value n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [value, ih]

private theorem value_add (n : ℕ) (f g : ℕ → ℕ) :
    value n (fun k => f k + g k) = value n f + value n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [value]
    rw [ih (fun k => f (k+1)) (fun k => g (k+1))]
    omega

private theorem value_inj (n : ℕ) (f g : ℕ → ℕ)
    (hf : ∀ i < n, f i < 3) (hg : ∀ i < n, g i < 3)
    (h : value n f = value n g) : ∀ i < n, f i = g i := by
  induction n generalizing f g with
  | zero => omega
  | succ n ih =>
    simp only [value] at h
    have h0 := hf 0 (Nat.zero_lt_succ n)
    have h1 := hg 0 (Nat.zero_lt_succ n)
    have hc : f 0 = g 0 := by omega
    intro i hi
    cases i with
    | zero => exact hc
    | succ i =>
      exact ih (fun k => f (k+1)) (fun k => g (k+1))
        (fun k hk => hf _ (by omega)) (fun k hk => hg _ (by omega)) (by omega) i (by omega)

private theorem value_single (n e : ℕ) (he : e < n) :
    value n (fun k => if k = e then 1 else 0) = 3 ^ e := by
  induction n generalizing e with
  | zero => omega
  | succ n ih =>
    cases e with
    | zero => simp [value, value_zero]
    | succ e =>
      simp only [value, Nat.zero_ne_add_one, if_false, Nat.add_right_cancel_iff, zero_add]
      rw [ih e (by omega), pow_succ, Nat.mul_comm]

private def bit (S : Finset ℕ) (k : ℕ) : ℕ := if k ∈ S then 1 else 0

private theorem value_set (S : Finset ℕ) (n : ℕ) (hs : ∀ k ∈ S, k < n) :
    value n (bit S) = ∑ k ∈ S, 3 ^ k := by
  induction S using Finset.induction_on with
  | empty =>
    have he : bit (∅ : Finset ℕ) = (fun _ => 0) := by funext k; simp [bit]
    rw [he, value_zero, Finset.sum_empty]
  | @insert x s hx ih =>
    have he : bit (insert x s) = fun k => (if k = x then 1 else 0) + bit s k := by
      funext k
      by_cases h : k = x
      · subst k; simp [bit, hx]
      · simp [bit, h]
    rw [he, value_add, value_single n x (hs _ (Finset.mem_insert_self _ _)),
      ih (fun k hk => hs k (Finset.mem_insert_of_mem hk)), Finset.sum_insert hx]

private def places (f : Fin 6 → ℕ) : Finset ℕ :=
  Finset.univ.image (fun j => 6 * f j + j.val)

private theorem place_mem (f : Fin 6 → ℕ) (j : Fin 6) (k : ℕ) :
    6 * k + j.val ∈ places f ↔ k = f j := by
  constructor
  · intro h
    obtain ⟨i, _, e⟩ := Finset.mem_image.mp h
    have hi := i.isLt
    have hj := j.isLt
    have hij : i = j := Fin.ext (by omega)
    subst i
    omega
  · rintro rfl
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩

private def code (f : Fin 6 → ℕ) : ℕ := ∑ k ∈ places f, 3 ^ k

private theorem probe (S T U V : Finset ℕ)
    (h : (∑ k ∈ S, 3 ^ k) + (∑ k ∈ T, 3 ^ k) =
         (∑ k ∈ U, 3 ^ k) + (∑ k ∈ V, 3 ^ k)) (i : ℕ) :
    bit S i + bit T i = bit U i + bit V i := by
  let all := S ∪ T ∪ U ∪ V ∪ {i}
  let n := all.sup id + 1
  have bound {k : ℕ} (hk : k ∈ all) : k < n :=
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
  have bS (k : ℕ) (hk : k ∈ S) : k < n := bound (by simp [all, hk])
  have bT (k : ℕ) (hk : k ∈ T) : k < n := bound (by simp [all, hk])
  have bU (k : ℕ) (hk : k ∈ U) : k < n := bound (by simp [all, hk])
  have bV (k : ℕ) (hk : k ∈ V) : k < n := bound (by simp [all, hk])
  rw [← value_set S n bS, ← value_set T n bT, ← value_set U n bU, ← value_set V n bV,
    ← value_add, ← value_add] at h
  exact value_inj n _ _ (fun k _ => by simp only [bit]; split_ifs <;> decide)
    (fun k _ => by simp only [bit]; split_ifs <;> decide) h i (bound (by simp [all]))

private theorem match_of_counts {x y u v : ℕ}
    (h : ∀ k : ℕ, ((if k = x then 1 else 0) + (if k = y then 1 else 0) : ℕ) =
      (if k = u then 1 else 0) + (if k = v then 1 else 0)) :
    W69Projection.PairMatches x y u v := by
  by_cases hxu : x = u
  · subst u
    left
    refine ⟨rfl, ?_⟩
    have hh := h y
    by_contra hy
    simp [hy] at hh
  · have hxv : x = v := by
      by_contra hx
      have hh := h x
      simp [hxu, hx] at hh
    subst v
    right
    refine ⟨rfl, ?_⟩
    have hh := h y
    by_contra hy
    simp [hy, Nat.add_comm] at hh

private theorem row_match {f g r s : Fin 6 → ℕ}
    (h : code f + code g = code r + code s) (j : Fin 6) :
    W69Projection.PairMatches (f j) (g j) (r j) (s j) := by
  apply match_of_counts
  intro k
  simpa only [bit, place_mem] using probe (places f) (places g) (places r) (places s)
    h (6*k+j.val)

private def rows (a b c : ℕ) : Fin 6 → ℕ :=
  ![a, a+b, a+2*b, a+2*b+c, a+2*b+2*c, 2*a+2*b+2*c]

/-- The six ternary digits of the mark are all one and have distinct positions. -/
def mark (a b c : ℕ) : ℕ := code (rows a b c)

theorem mark_eq (a b c : ℕ) : mark a b c =
    3^(6*a) + 3^(6*(a+b)+1) + 3^(6*(a+2*b)+2) +
    3^(6*(a+2*b+c)+3) + 3^(6*(a+2*b+2*c)+4) +
    3^(6*(2*a+2*b+2*c)+5) := by
  unfold mark code places
  rw [Finset.sum_image (fun i _ j _ hij => Fin.ext (by
    have hi := i.isLt
    have hj := j.isLt
    omega))]
  simp [Fin.sum_univ_succ, rows, Nat.add_assoc]

/-- The set of all six-digit marks. -/
def family : Set ℕ := {m | ∃ a b c, m = mark a b c}

theorem family_isSidon : IsSidon family := by
  rintro _ ⟨a,b,c,rfl⟩ _ ⟨x,y,z,rfl⟩ _ ⟨d,e,f,rfl⟩ _ ⟨u,v,w,rfl⟩ h
  have hrow := row_match (f := rows a b c) (g := rows d e f)
    (r := rows x y z) (s := rows u v w) h
  rcases W69Projection.recover (hrow 0) (hrow 1) (hrow 2) (hrow 3) (hrow 4) (hrow 5) with
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩

end W69Cubic
