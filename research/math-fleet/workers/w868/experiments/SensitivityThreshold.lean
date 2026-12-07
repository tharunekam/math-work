import W868Draft.RowSensitivity
import W868Draft.CompletePalette
import W868Draft.EarlierColouring

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

namespace W868.OnlineHistories
open SimpleGraph W868.TracePrecolouring W868.CompletePalette

variable {I : Type*} [LinearOrder I]

private theorem combine {V : Type*} (D : SimpleGraph V) (a : Covered D) (b : Covered Dᶜ) :
    Covered (⊤ : SimpleGraph V) := by
  classical
  obtain ⟨f,fa⟩ := a
  obtain ⟨g,ga⟩ := b
  let col (x y : V) := if D.Adj x y then 2 * f x y else 2 * g x y + 1
  refine ⟨col,?_,?_⟩
  · intro x y
    simp only [col,D.adj_comm x y,fa.sym x y,ga.sym x y]
  · intro x y z k xy xz yz p q s
    by_cases ab : D.Adj x y <;> by_cases ac : D.Adj x z <;> by_cases bc : D.Adj y z <;>
      simp only [col,ab,ac,bc,ite_true,ite_false] at p q s <;> first
      | exact fa.noTri x y z (f x y) (by assumption) (by assumption) (by assumption)
          rfl (by omega) (by omega)
      | exact ga.noTri x y z (g x y) ⟨xy.ne,by assumption⟩ ⟨xz.ne,by assumption⟩
          ⟨yz.ne,by assumption⟩ rfl (by omega) (by omega)
      | omega

/-- On every induced set of indices the sensitivity graph has the same
countable-cover threshold as the complete graph on that set. -/
theorem sensitive_on_iff (r : Stage I → I → ℕ) (win : winsTwo r) (S : Set I) :
    Covered ((dependency r).comap ((↑) : S → I)) ↔ Nonempty (S ↪ (ℕ → Bool)) := by
  let D := (dependency r).comap ((↑) : S → I)
  constructor
  · intro d
    apply complete_covered_iff.mp (combine D d ?_)
    obtain ⟨g,safe⟩ := insensitive_covered r win
    refine ⟨fun x y => g x.val y.val,fun _ _ => safe.sym _ _,?_⟩
    intro x y z k xy xz yz
    have edge {u v : S} (a : Dᶜ.Adj u v) : (dependency r)ᶜ.Adj u.val v.val :=
      ⟨fun eq => a.ne (Subtype.ext eq),a.2⟩
    exact safe.noTri _ _ _ k (edge xy) (edge xz) (edge yz)
  · intro small
    obtain ⟨c,safe⟩ := complete_covered_iff.mpr small
    exact ⟨c,safe.sym,fun x y z k xy xz yz => safe.noTri x y z k xy.ne xz.ne yz.ne⟩

/-- A one-row rule may read the entire earlier neighbourhood of the current
vertex, but its answer cannot depend on edges between earlier vertices. -/
def UsesOneRow (r : Stage I → I → ℕ) : Prop :=
  ∀ u v : Stage I, u.last = v.last →
    (∀ z, u.graph.Adj z u.last ↔ v.graph.Adj z v.last) →
    ∀ i, i < u.last → r u i = r v i

private theorem latest_neighbours (u v z : I) :
    (extraRow u v).graph.Adj z v ↔ z < v := by
  change (((z < v ∧ (v = u ∨ v = v)) ∨ (v < z ∧ (z = u ∨ z = v))) ∧ z ≤ v ∧ v ≤ v) ↔ _
  grind

/-- The sharp continuum threshold already occurs for inputs with just two nonempty rows. -/
theorem one_row_iff :
    (∃ r : Stage I → I → ℕ, UsesOneRow r ∧ winsTwo r) ↔ Nonempty (I ↪ (ℕ → Bool)) := by
  constructor
  · rintro ⟨r,locality,win⟩
    have same (u v : I) (uv : u < v) : ¬ affected r u v := by
      rintro ⟨i,iu,diff⟩
      exact diff (locality (extraRow u v) (oneRow v) rfl
        (fun z => (latest_neighbours u v z).trans (latest_neighbours v v z).symm) i
        (iu.trans_lt uv))
    have empty : dependency r = ⊥ := by
      ext u v
      exact ⟨fun e => e.elim (fun a => (same _ _ a.1 a.2).elim)
        (fun a => (same _ _ a.1 a.2).elim),False.elim⟩
    have covered := insensitive_covered r win
    rw [empty,compl_bot] at covered
    exact complete_covered_iff.mp covered
  · intro small
    obtain ⟨c,safe⟩ := complete_covered_iff.mpr small
    let r (s : Stage I) (i : I) := c i s.last
    refine ⟨r,fun u v eq _ i _ => congrArg (c i) eq,?_⟩
    intro u v
    let G := twoCentres u v
    let F := twoCentres_free u v
    let col (x y : I) := paint r (point G F x) (point G F y)
    have eqc {x y : I} (ne : x ≠ y) : col x y = c x y := by
      change (if x < y then c x y else if y < x then c y x else 0) = _
      rcases lt_or_gt_of_ne ne with h|h
      · simp [h]
      · simp [h,h.not_gt,safe.sym y x]
    refine ⟨?_,?_⟩
    · intro x y
      by_cases eq : x = y
      · subst y
        rfl
      · exact (eqc eq).trans ((safe.sym _ _).trans (eqc (Ne.symm eq)).symm)
    · intro x y z k xy xz yz a b d
      exact safe.noTri x y z k xy.ne xz.ne yz.ne ((eqc xy.ne).symm.trans a)
        ((eqc xz.ne).symm.trans b) ((eqc yz.ne).symm.trans d)

universe u

/-- Outside a set of size at most continuum, a winning rule has continuum
many individually pivotal earlier rows already on its one-star baseline. -/
theorem few_cheap_rows {A : Type u} [LinearOrder A] [WellFoundedLT A]
    (r : Stage A → A → ℕ) (win : winsTwo r) :
    let S := {v : A | Cardinal.mk {w : A // w < v ∧ affected r w v} <
      Cardinal.mk (ULift.{u} (ℕ → Bool))}
    Nonempty (S ↪ (ℕ → Bool)) := by
  let K := ULift.{u} (ℕ → Bool)
  let S := {v : A | Cardinal.mk {w : A // w < v ∧ affected r w v} < Cardinal.mk K}
  let D := (dependency r).comap ((↑) : S → A)
  apply (sensitive_on_iff r win S).mp
  have small (x : S) : Cardinal.mk {y : S // y < x ∧ D.Adj y x} < Cardinal.mk K := by
    let f (y : {y : S // y < x ∧ D.Adj y x}) : {w : A // w < x.val ∧ affected r w x.val} :=
      ⟨y.val.val,y.property.1,(y.property.2.resolve_right (fun rev => rev.1.not_ge y.property.1.le)).2⟩
    have inject : Function.Injective f := fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun w : {w : A // w < x.val ∧ affected r w x.val} => w.val) e))
    exact (Cardinal.mk_le_of_injective inject).trans_lt x.property
  obtain ⟨col⟩ := W868.EarlierColouring.greedy D (· < ·) wellFounded_lt
    (fun _ _ e => lt_or_gt_of_ne e.ne) small
  obtain ⟨c,safe⟩ := complete_covered_iff.mpr (show Nonempty ((ℕ → Bool) ↪ (ℕ → Bool)) from ⟨Function.Embedding.refl _⟩)
  let code (x : S) : ℕ → Bool := (col x).down
  have diff {x y : S} (e : D.Adj x y) : code x ≠ code y := by
    intro h
    exact col.map_rel' e (Equiv.ulift.injective h)
  exact ⟨fun x y => c (code x) (code y),fun _ _ => safe.sym _ _,
    fun _ _ _ k xy xz yz => safe.noTri _ _ _ k (diff xy) (diff xz) (diff yz)⟩

end W868.OnlineHistories

#print axioms W868.OnlineHistories.sensitive_on_iff
#print axioms W868.OnlineHistories.one_row_iff
#print axioms W868.OnlineHistories.few_cheap_rows
