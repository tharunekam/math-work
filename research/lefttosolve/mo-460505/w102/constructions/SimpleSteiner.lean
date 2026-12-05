prelude
import Init.Data.List.Perm
import Init.Omega

namespace SimpleSteiner

structure System (α : Type) where
  join : α → α → α
  idem (a : α) : join a a = a
  comm (a b : α) : join a b = join b a
  inv (a b : α) : join a (join a b) = b

variable {α β : Type}

def Line (S : System α) (a b x : α) : Prop := x = a ∨ x = b ∨ x = S.join a b

inductive Hull (S : System α) (a b c : α) : α → Prop where
  | first : Hull S a b c a
  | second : Hull S a b c b
  | third : Hull S a b c c
  | join {x y} : Hull S a b c x → Hull S a b c y → Hull S a b c (S.join x y)

theorem line_closed (S : System α) {a b x y : α} (hx : Line S a b x) (hy : Line S a b y) :
    Line S a b (S.join x y) := by
  have hba : S.join b (S.join a b) = a := by rw [S.comm a b, S.inv]
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    simp only [Line, S.idem, S.inv, hba, true_or, or_true, eq_self]
  · exact Or.inr (Or.inr (S.comm _ _))
  · exact Or.inr (Or.inl ((S.comm _ _).trans (S.inv _ _)))
  · exact Or.inl ((S.comm _ _).trans hba)

/-- Any noncollinear triple in a plane generates that same plane. -/
def UniformHulls (S : System α) : Prop :=
  ∀ {a b c x y z}, ¬ Line S a b c →
    Hull S a b c x → Hull S a b c y → Hull S a b c z →
    x ≠ y → ¬ Line S x y z → ∀ {u}, Hull S a b c u → Hull S x y z u

/-- Each plane contains a list of at least ten distinct points. -/
def LargePlanes (S : System α) : Prop :=
  ∀ {a b c}, a ≠ b → ¬ Line S a b c →
    ∃ l : List α, l.Nodup ∧ 9 < l.length ∧ ∀ x ∈ l, Hull S a b c x

private theorem hull_closed_property {S : System α} {C : α → Prop} {a b c : α}
    (ha : C a) (hb : C b) (hc : C c) (h : ∀ {x y}, C x → C y → C (S.join x y)) :
    ∀ {x}, Hull S a b c x → C x := by
  intro x hx
  induction hx with
  | first => exact ha
  | second => exact hb
  | third => exact hc
  | join _ _ ih ih' => exact h ih ih'

/-- A proper closed section of a plane is covered by at most three points. -/
private theorem cover_section {S : System α} (uniform : UniformHulls S) {a b c : α}
    (hn : ¬ Line S a b c) (C : α → Prop)
    (hclosed : ∀ {x y}, C x → C y → C (S.join x y))
    (hproper : ∃ x, Hull S a b c x ∧ ¬ C x) :
    ∃ u v w : α, ∀ x, Hull S a b c x → C x → x ∈ [u,v,w] := by
  classical
  by_cases htwo : ∃ u v, Hull S a b c u ∧ C u ∧ Hull S a b c v ∧ C v ∧ u ≠ v
  · obtain ⟨u,v,hu,hcu,hv,hcv,huv⟩ := htwo
    refine ⟨u,v,S.join u v, ?_⟩
    intro x hx hcx
    have hl : Line S u v x := by
      apply Classical.byContradiction
      intro hnot
      obtain ⟨y,hy,hcy⟩ := hproper
      exact hcy (hull_closed_property hcu hcv hcx hclosed
        (uniform hn hu hv hx huv hnot hy))
    simpa only [Line, List.mem_cons, List.not_mem_nil, or_false] using hl
  · by_cases hone : ∃ u, Hull S a b c u ∧ C u
    · obtain ⟨u,hu,hcu⟩ := hone
      refine ⟨u,u,u, ?_⟩
      intro x hx hcx
      have hxu : x = u := by
        apply Classical.byContradiction
        intro hne
        exact htwo ⟨x,u,hx,hcx,hu,hcu,hne⟩
      simp [hxu]
    · exact ⟨a,a,a, fun x hx hcx => (hone ⟨x,hx,hcx⟩).elim⟩

/-- A homomorphism is injective or constant when all triangle hulls regenerate
from each of their triangles and have at least ten points. -/
theorem injective_or_constant {S : System α} {T : System β} (uniform : UniformHulls S)
    (large : LargePlanes S) (f : α → β)
    (hmap : ∀ x y, f (S.join x y) = T.join (f x) (f y)) :
    (∀ {x y}, f x = f y → x = y) ∨ (∀ x y, f x = f y) := by
  classical
  by_cases hinj : ∀ (x y : α), f x = f y → x = y
  · exact Or.inl (fun {x y} => hinj x y)
  · right
    have hpair : ∃ a b : α, f a = f b ∧ a ≠ b := by
      apply Classical.byContradiction
      intro hn
      apply hinj
      intro a b hf
      apply Classical.byContradiction
      intro hab
      exact hn ⟨a,b,hf,hab⟩
    obtain ⟨a,b,hab,hab'⟩ := hpair
    have heach (c : α) : f c = f a := by
      apply Classical.byContradiction
      intro hc
      have hn : ¬ Line S a b c := by
        rintro (rfl | rfl | rfl)
        · exact hc rfl
        · exact hc hab.symm
        · exact hc (by rw [hmap, ← hab, T.idem])
      have hfib (v : β) {x y : α} (hx : f x = v) (hy : f y = v) : f (S.join x y) = v := by
        rw [hmap,hx,hy,T.idem]
      have hproper (v : β) : ∃ x, Hull S a b c x ∧ ¬ f x = v := by
        by_cases ha : f a = v
        · exact ⟨c, .third, fun h => hc (h.trans ha.symm)⟩
        · exact ⟨a, .first, ha⟩
      have hinside : ∀ {x}, Hull S a b c x → Line T (f a) (f c) (f x) := by
        apply hull_closed_property (S := S) (a := a) (b := b) (c := c)
          (C := fun x => Line T (f a) (f c) (f x))
          (Or.inl rfl) (Or.inl hab.symm) (Or.inr (Or.inl rfl))
        intro x y hx hy
        rw [hmap]
        exact line_closed T hx hy
      obtain ⟨u,v,w,h1⟩ := cover_section uniform hn (fun x => f x = f a) (hfib _) (hproper _)
      obtain ⟨i,j,k,h2⟩ := cover_section uniform hn (fun x => f x = f c) (hfib _) (hproper _)
      obtain ⟨r,s,t,h3⟩ := cover_section uniform hn (fun x => f x = T.join (f a) (f c))
        (hfib _) (hproper _)
      obtain ⟨xs,hnodup,hlen,hxs⟩ := large hab' hn
      have hsub : xs ⊆ (([u,v,w] ++ [i,j,k]) ++ [r,s,t]) := by
        intro x hx
        have hP := hxs x hx
        rcases hinside hP with h | h | h
        · exact List.mem_append_left _ (List.mem_append_left _ (h1 _ hP h))
        · exact List.mem_append_left _ (List.mem_append_right _ (h2 _ hP h))
        · exact List.mem_append_right _ (h3 _ hP h)
      have hlen' : xs.length ≤ 9 := hnodup.length_le_of_subset hsub
      omega
    exact fun x y => (heach x).trans (heach y).symm

#print axioms injective_or_constant
end SimpleSteiner
