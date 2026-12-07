import W868Draft.InfinitePaletteCore
import W868Draft.TracePrecolouring

set_option autoImplicit false
set_option warningAsError true

namespace W868.InfinitePaletteCore
universe u v
variable {V : Type u} {C : Type v}

/-- The largest induced set with infinitely many internal colours at every vertex. -/
def core (G : SimpleGraph V) (c : V → V → C) : Set V :=
  ⋃₀ {S | InfiniteInside G c S}

theorem subset_core (G : SimpleGraph V) (c : V → V → C) {S : Set V}
    (h : InfiniteInside G c S) : S ⊆ core G c := Set.subset_sUnion_of_mem h

theorem core_stable (G : SimpleGraph V) (c : V → V → C) : InfiniteInside G c (core G c) := by
  rintro x ⟨S, stable, hx⟩ p
  obtain ⟨y,hy,xy,miss⟩ := stable x hx p
  exact ⟨y, subset_core G c stable hy, xy, miss⟩

theorem canonical_arrow (G : SimpleGraph V) (c : V → V → C) (sym : ∀ x y, c x y = c y x)
    (Q : Set V → Prop) (mono : Monotone Q) (K : Type*)
    (escaping : ∀ S : Set V, Q S → ∀ p : Finset C,
      ∃ x ∈ S, ∃ y ∈ S, G.Adj x y ∧ c x y ∉ p)
    (ramsey : Arrow Q (Finset C ⊕ K) Set.univ) : Arrow Q K (core G c) := by
  obtain ⟨S, stable, keep⟩ := inherits_arrow G c sym Q K escaping ramsey
  intro paint
  obtain ⟨k,hk⟩ := keep paint
  have inclusion : {x | x ∈ S ∧ paint x = k} ⊆ {x | x ∈ core G c ∧ paint x = k} :=
    fun _ h => ⟨subset_core G c stable h.1, h.2⟩
  exact ⟨k, mono inclusion hk⟩

def LocallyFinitePalette (G : SimpleGraph V) (c : V → V → ℕ) : Prop :=
  ∀ x, ∃ p : Finset ℕ, ∀ y, G.Adj x y → c x y ∈ p

private def mix (i j old : ℕ) : ℕ :=
  if i = j then 2 * old + 1 else 2 * min i j

private theorem mix_comm (i j k : ℕ) : mix i j k = mix j i k := by
  unfold mix
  split_ifs <;> omega

private theorem mono_mix {a b c x y z n : ℕ}
    (ab : mix a b x = n) (ac : mix a c y = n) (bc : mix b c z = n) : x = y ∧ x = z := by
  unfold mix at ab ac bc
  split_ifs at * <;> omega

/-- A countable partition into pieces using finitely many edge colours yields
a locally finite, triangle-safe recolouring. -/
theorem recolour (G : SimpleGraph V) (c : V → V → ℕ) (safe : W868.TracePrecolouring.Good G c)
    (mark : V → Finset ℕ)
    (bounded : ∀ x y, mark x = mark y → G.Adj x y → c x y ∈ mark x) :
    ∃ d, W868.TracePrecolouring.Good G d ∧ LocallyFinitePalette G d := by
  classical
  let i (x : V) := Encodable.encode (mark x)
  let d (x y : V) := mix (i x) (i y) (c x y)
  refine ⟨d, ⟨?_,?_⟩, ?_⟩
  · intro x y
    exact (mix_comm _ _ _).trans (congrArg (mix (i y) (i x)) (safe.sym x y))
  · intro x y z n xy xz yz a b e
    obtain ⟨h₁,h₂⟩ := mono_mix a b e
    exact safe.noTri x y z (c x y) xy xz yz rfl h₁.symm h₂.symm
  · intro x
    refine ⟨Finset.Iic (2*i x) ∪ (mark x).image (fun k => 2*k+1), ?_⟩
    intro y xy
    by_cases eq : i x = i y
    · apply Finset.mem_union_right
      have same : mark x = mark y := Encodable.encode_injective eq
      simpa only [d, mix, ite_eq_left eq] using
        Finset.mem_image_of_mem (fun k => 2*k+1) (bounded x y same xy)
    · apply Finset.mem_union_left
      rw [Finset.mem_Iic]
      simp only [d, mix, ite_eq_right eq]
      exact Nat.mul_le_mul_left _ (min_le_left _ _)

/-- The existence of a locally finite avoiding colouring is exactly equivalent
to the existence of an avoiding colouring with empty maximum infinite-colour core. -/
theorem locally_finite_iff_empty_core (G : SimpleGraph V) :
    (∃ c, W868.TracePrecolouring.Good G c ∧ LocallyFinitePalette G c) ↔
    ∃ c, W868.TracePrecolouring.Good G c ∧ core G c = ∅ := by
  constructor
  · rintro ⟨c,safe,finite⟩
    refine ⟨c,safe,Set.eq_empty_iff_forall_notMem.mpr ?_⟩
    intro x hx
    obtain ⟨p,bound⟩ := finite x
    obtain ⟨y,_,xy,outside⟩ := core_stable G c x hx p
    exact outside (bound y xy)
  · rintro ⟨c,safe,empty⟩
    obtain ⟨S,stable,mark,bound⟩ := decompose G c safe.sym
    have out (x : V) : x ∉ S := by
      intro h
      have mem := subset_core G c stable h
      simp only [empty, Set.mem_empty_iff_false] at mem
    exact recolour G c safe mark (fun x y => bound x (out x) y (out y))

end W868.InfinitePaletteCore
#print axioms W868.InfinitePaletteCore.core_stable
#print axioms W868.InfinitePaletteCore.canonical_arrow
#print axioms W868.InfinitePaletteCore.recolour
#print axioms W868.InfinitePaletteCore.locally_finite_iff_empty_core
