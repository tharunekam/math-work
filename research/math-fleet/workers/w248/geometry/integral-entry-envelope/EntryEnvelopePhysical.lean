prelude
import EntryEnvelopePhases

namespace MO515077.EntryEnvelope

inductive Mark where
  | S | Si | T | Ti
  deriving DecidableEq

structure Column where
  x : Int
  y : Int
  deriving DecidableEq

def marked : Mark → Column → Column
  | .S, p => ⟨-p.y,p.x⟩
  | .Si, p => ⟨p.y,-p.x⟩
  | .T, p => ⟨p.x+p.y,p.y⟩
  | .Ti, p => ⟨p.x-p.y,p.y⟩

def guide : Mark → Bool
  | .S | .Si => false
  | .T | .Ti => true

abbrev Fits (x : Int) (h : Nat) := -(h : Int) ≤ x ∧ x ≤ (h : Int)
abbrev Within (c : Column) (p : Pair) := Fits c.x p.x ∧ Fits c.y p.y

theorem marked_bound (e : Mark) (c : Column) (p : Pair) (h : Within c p) :
    Within (marked e c) (operation (guide e) p) := by
  obtain ⟨⟨a,b⟩,⟨f,g⟩⟩ := h
  cases e <;> simp [Within,Fits,marked,guide,operation] <;> omega

theorem within_mono {c : Column} {p v : Pair} (h : Within c p) (le : Le p v) :
    Within c v := by
  obtain ⟨⟨a,b⟩,⟨f,g⟩⟩ := h
  obtain ⟨hx,hy⟩ := le
  constructor <;> constructor <;> omega

def follow : List Mark → Column → Column
  | [], c => c
  | e::w, c => follow w (marked e c)

theorem extend (w : List Mark) (c : Column) (p : Pair) (k : Nat) (hp : Reach k p)
    (hc : Within c p) : ∃ v, Reach (k+w.length) v ∧ Within (follow w c) v := by
  induction w generalizing c p k with
  | nil => exact ⟨p,hp,hc⟩
  | cons e w ih =>
    have hv : Reach (k+1) (operation (guide e) p) := ⟨p,guide e,hp,rfl⟩
    obtain ⟨v,hr,hh⟩ := ih (marked e c) (operation (guide e) p) (k+1) hv (marked_bound e c p hc)
    have he : k+(e::w).length=(k+1)+w.length := by simp only [List.length_cons]; omega
    exact ⟨v,by rw [he]; exact hr,hh⟩

theorem pad {k : Nat} {p : Pair} (hp : Reach k p) (j : Nat) :
    ∃ v, Reach (k+j) v ∧ Le p v := by
  induction j with
  | zero => exact ⟨p,hp,Nat.le_refl _,Nat.le_refl _⟩
  | succ j ih =>
    obtain ⟨v,hv,h⟩ := ih
    refine ⟨operation true v,⟨v,true,hv,rfl⟩,?_,?_⟩
    · change p.x ≤ v.x+v.y
      exact Nat.le_trans h.1 (Nat.le_add_right _ _)
    · exact h.2

theorem one_le_max {r H : Nat} (h : Maximum r H) : 1 ≤ H := by
  have seed : Reach 0 ⟨1,1⟩ := rfl
  obtain ⟨v,hv,hle⟩ := pad seed r
  exact Nat.le_trans hle.1 (h.1 v (by simpa using hv)).1

theorem physical_column_bound {r H : Nat} (peak : Maximum r H) (w : List Mark)
    (hw : w.length ≤ r+1) (c : Column) (hc : c=⟨1,0⟩ ∨ c=⟨0,1⟩) :
    Within (follow w c) ⟨H,H⟩ := by
  have seed : Reach 0 ⟨1,1⟩ := rfl
  cases w with
  | nil =>
    have hh := one_le_max peak
    rcases hc with rfl | rfl <;> simp [follow,Within,Fits] <;> omega
  | cons e w =>
    have fits : Within (marked e c) ⟨1,1⟩ := by
      rcases hc with rfl | rfl <;> cases e <;> decide
    obtain ⟨u,hu,he⟩ := extend w (marked e c) ⟨1,1⟩ 0 seed fits
    have hw' : w.length ≤ r := by simpa using hw
    obtain ⟨v,hv,le⟩ := pad hu (r-w.length)
    have hr : 0+w.length+(r-w.length)=r := by omega
    rw [hr] at hv
    exact within_mono (within_mono he le) (peak.1 v hv)

abbrev Congruent (n : Nat) (x y : Int) := ∃ k : Int, x-y=k*(n : Int)

theorem congruence_injective {n H : Nat} {x y : Int} (h : 2*H<n)
    (hx : Fits x H) (hy : Fits y H) (e : Congruent n x y) : x=y := by
  obtain ⟨a,b⟩ := hx
  obtain ⟨c,d⟩ := hy
  obtain ⟨k,hk⟩ := e
  by_cases hp : 1 ≤ k
  · have hm := Int.mul_le_mul_of_nonneg_right hp (by omega : 0 ≤ (n : Int))
    simp at hm
    omega
  by_cases hn : k ≤ -1
  · have hm := Int.mul_le_mul_of_nonneg_right hn (by omega : 0 ≤ (n : Int))
    simp at hm
    omega
  have : k=0 := by omega
  rw [this] at hk
  simp at hk
  omega

structure Matrix where
  left : Column
  right : Column
  deriving DecidableEq

def matrixOf (w : List Mark) : Matrix := ⟨follow w ⟨1,0⟩, follow w ⟨0,1⟩⟩

abbrev MatrixCongruent (n : Nat) (u v : Matrix) :=
  Congruent n u.left.x v.left.x ∧ Congruent n u.left.y v.left.y ∧
  Congruent n u.right.x v.right.x ∧ Congruent n u.right.y v.right.y

private theorem matrix_ext (x y : Matrix)
    (e₁ : x.left.x=y.left.x) (e₂ : x.left.y=y.left.y)
    (e₃ : x.right.x=y.right.x) (e₄ : x.right.y=y.right.y) : x=y := by
  cases x with
  | mk xl xr =>
    cases y with
    | mk yl yr =>
      cases xl; cases xr; cases yl; cases yr
      simp_all

theorem physical_ball_injective {r H n : Nat} (peak : Maximum r H) (hn : 2*H<n)
    (u v : List Mark) (hu : u.length ≤ r+1) (hv : v.length ≤ r+1)
    (h : MatrixCongruent n (matrixOf u) (matrixOf v)) : matrixOf u=matrixOf v := by
  have a := physical_column_bound peak u hu ⟨1,0⟩ (Or.inl rfl)
  have b := physical_column_bound peak u hu ⟨0,1⟩ (Or.inr rfl)
  have c := physical_column_bound peak v hv ⟨1,0⟩ (Or.inl rfl)
  have d := physical_column_bound peak v hv ⟨0,1⟩ (Or.inr rfl)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have e₁ := congruence_injective hn a.1 c.1 h₁
  have e₂ := congruence_injective hn a.2 c.2 h₂
  have e₃ := congruence_injective hn b.1 d.1 h₃
  have e₄ := congruence_injective hn b.2 d.2 h₄
  change (matrixOf u).left.x=(matrixOf v).left.x at e₁
  change (matrixOf u).left.y=(matrixOf v).left.y at e₂
  change (matrixOf u).right.x=(matrixOf v).right.x at e₃
  change (matrixOf u).right.y=(matrixOf v).right.y at e₄
  exact matrix_ext _ _ e₁ e₂ e₃ e₄

theorem matrix_congr_refl (n : Nat) (x : Matrix) : MatrixCongruent n x x := by
  exact ⟨⟨0,by simp⟩,⟨0,by simp⟩,⟨0,by simp⟩,⟨0,by simp⟩⟩

theorem physical_shortest_iff {r H n : Nat} (peak : Maximum r H) (hn : 2*H<n)
    (u : List Mark) (hu : u.length ≤ r+1) :
    (∀ v : List Mark, v.length<u.length → ¬ MatrixCongruent n (matrixOf u) (matrixOf v)) ↔
    (∀ v : List Mark, v.length<u.length → matrixOf u≠matrixOf v) := by
  constructor
  · intro all v lv eq
    apply all v lv
    rw [eq]
    exact matrix_congr_refl _ _
  · intro all v lv congr
    exact all v lv (physical_ball_injective peak hn u v hu (by omega) congr)

#print axioms physical_shortest_iff

#print axioms physical_column_bound
#print axioms congruence_injective
#print axioms physical_ball_injective

end MO515077.EntryEnvelope
