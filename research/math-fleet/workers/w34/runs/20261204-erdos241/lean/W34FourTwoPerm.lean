import W34FourTwoInterval

/-!
# Permutations of the ordered coordinates of a four-against-two fiber
-/

open scoped BigOperators

namespace W34FourTwoPerm

open W34Energy W34FourTwoInterval

def pos (p : Six) : Fin 4 → ℕ := ![p.1.1, p.1.2, p.2.1.1, p.2.1.2]
def neg (p : Six) : Fin 2 → ℕ := ![p.2.2.1, p.2.2.2]

def pack (a : Fin 4 → ℕ) (b : Fin 2 → ℕ) : Six :=
  ⟨(a 0, a 1), ((a 2, a 3), (b 0, b 1))⟩

theorem pos_pack (a : Fin 4 → ℕ) (b : Fin 2 → ℕ) (i : Fin 4) :
    pos (pack a b) i = a i := by fin_cases i <;> rfl

theorem neg_pack (a : Fin 4 → ℕ) (b : Fin 2 → ℕ) (j : Fin 2) :
    neg (pack a b) j = b j := by fin_cases j <;> rfl

theorem pack_pos_neg (p : Six) : pack (pos p) (neg p) = p := by
  rcases p with ⟨⟨a,b⟩, ⟨⟨c,d⟩,⟨u,v⟩⟩⟩
  rfl

theorem mem_iff_values {A : Finset ℕ} {t : ℤ} {p : Six} :
    p ∈ fourTwoFiber A t ↔ (∀ i, pos p i ∈ A) ∧ (∀ j, neg p j ∈ A) ∧
      (∑ i, (pos p i : ℤ)) - (∑ j, (neg p j : ℤ)) = t := by
  rw [mem_fourTwoFiber]
  have hp : (∑ i, (pos p i : ℤ)) =
      (p.1.1 : ℤ) + p.1.2 + p.2.1.1 + p.2.1.2 := by
    simp [Fin.sum_univ_succ, pos, add_assoc]
  have hn : (∑ j, (neg p j : ℤ)) = (p.2.2.1 : ℤ) + p.2.2.2 := by
    simp [Fin.sum_univ_succ, neg]
  rw [hp, hn]
  constructor
  · rintro ⟨ha,hb,hc,hd,hu,hv,hs⟩
    refine ⟨?_, ?_, by omega⟩
    · intro i
      fin_cases i <;> first | exact ha | exact hb | exact hc | exact hd
    · intro j
      fin_cases j <;> first | exact hu | exact hv
  · rintro ⟨hP,hQ,hs⟩
    exact ⟨hP 0, hP 1, hP 2, hP 3, hQ 0, hQ 1, by omega⟩

def reindex (π : Equiv.Perm (Fin 4)) (τ : Equiv.Perm (Fin 2)) (p : Six) : Six :=
  pack (fun i => pos p (π i)) (fun j => neg p (τ j))

theorem reindex_injective (π : Equiv.Perm (Fin 4)) (τ : Equiv.Perm (Fin 2)) :
    Function.Injective (reindex π τ) := by
  apply Function.LeftInverse.injective (g := reindex π.symm τ.symm)
  intro p
  unfold reindex
  simp only [pos_pack, neg_pack, Equiv.apply_symm_apply]
  exact pack_pos_neg p

theorem reindex_mem {A : Finset ℕ} {t : ℤ} {p : Six} (hp : p ∈ fourTwoFiber A t)
    (π : Equiv.Perm (Fin 4)) (τ : Equiv.Perm (Fin 2)) :
    reindex π τ p ∈ fourTwoFiber A t := by
  obtain ⟨ha,hb,hs⟩ := mem_iff_values.mp hp
  apply mem_iff_values.mpr
  refine ⟨fun i => by simpa only [reindex,pos_pack] using ha (π i),
    fun j => by simpa only [reindex,neg_pack] using hb (τ j), ?_⟩
  simp only [reindex, pos_pack, neg_pack]
  rw [Equiv.sum_comp π (fun i => (pos p i : ℤ)), Equiv.sum_comp τ (fun j => (neg p j : ℤ))]
  exact hs

theorem exists_perm_pair {α : Type*} [DecidableEq α] {a b i j : α}
    (hab : a ≠ b) (hij : i ≠ j) :
    ∃ π : Equiv.Perm α, π a = i ∧ π b = j := by
  let σ := Equiv.swap a i
  have hσ : σ a = i := Equiv.swap_apply_left _ _
  let k := σ.symm j
  have hk : a ≠ k := by
    intro h
    have he := congrArg σ h
    change σ a = σ (σ.symm j) at he
    rw [hσ, Equiv.apply_symm_apply] at he
    exact hij he
  let τ := Equiv.swap b k
  refine ⟨τ.trans σ, ?_, ?_⟩
  · change σ (Equiv.swap b k a) = i
    rw [Equiv.swap_apply_of_ne_of_ne hab hk, hσ]
  · change σ (Equiv.swap b k b) = j
    rw [Equiv.swap_apply_left]
    exact σ.apply_symm_apply j

def repeatPos (A : Finset ℕ) (t : ℤ) (i j : Fin 4) : Finset Six :=
  (fourTwoFiber A t).filter (fun p => pos p i = pos p j)

def repeatCross (A : Finset ℕ) (t : ℤ) (i : Fin 4) (j : Fin 2) : Finset Six :=
  (fourTwoFiber A t).filter (fun p => pos p i = neg p j)

theorem repeatPos_le_first (A : Finset ℕ) (t : ℤ) {i j : Fin 4} (hij : i ≠ j) :
    (repeatPos A t i j).card ≤ (repeatPos A t 0 1).card := by
  obtain ⟨π,h0,h1⟩ := exists_perm_pair (show (0:Fin 4) ≠ 1 by decide) hij
  apply Finset.card_le_card_of_injOn (reindex π (Equiv.refl _))
  · intro p hp
    obtain ⟨hP,he⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨reindex_mem hP _ _,
      by simpa only [reindex, pos_pack, h0, h1] using he⟩
  · exact (reindex_injective _ _).injOn

theorem repeatCross_le_first (A : Finset ℕ) (t : ℤ) (i : Fin 4) (j : Fin 2) :
    (repeatCross A t i j).card ≤ (repeatCross A t 0 0).card := by
  let π := Equiv.swap (0:Fin 4) i
  let τ := Equiv.swap (0:Fin 2) j
  apply Finset.card_le_card_of_injOn (reindex π τ)
  · intro p hp
    obtain ⟨hP,he⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨reindex_mem hP _ _,
      by simpa only [reindex, pos_pack, neg_pack, π, τ, Equiv.swap_apply_left] using he⟩
  · exact (reindex_injective _ _).injOn

end W34FourTwoPerm
