import SchurCapacityCertificate

open Std Lean.Grind W113.FiniteCapacityInterpolation W113.SquareCapacityCertificate W113.SchurCapacityCertificate
namespace W113.IntegerSchurLift

variable {R : Type u} {ρ : Type v}
variable [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
attribute [local instance] Semiring.natCast Ring.intCast

theorem cast_le {a b : Int} (h : a ≤ b) : (a:R) ≤ (b:R) := by
  by_cases ok : (a:R) ≤ (b:R)
  · exact ok
  · have hn : (b:R) < (a:R) := by grind
    have := OrderedRing.lt_of_intCast_lt_intCast b a hn
    omega

theorem cast_lt {a b : Int} (h : a < b) : (a:R) < (b:R) := by
  by_cases ok : (a:R) < (b:R)
  · exact ok
  · have hn : (b:R) ≤ (a:R) := by grind
    have := OrderedRing.le_of_intCast_le_intCast b a hn
    omega

def castMatrix (M : ρ → ρ → Int) (i j : ρ) : R := (M i j:R)

theorem square_lift {l : List ρ} {M : ρ → ρ → Int} (c : Certificate l M) :
    Certificate l (castMatrix (R:=R) M) := by
  induction c with
  | entries M h =>
    apply Certificate.entries
    intro i hi j hj
    simpa only [castMatrix, Ring.intCast_zero] using (cast_le (R:=R) (h i hi j hj))
  | square b f h =>
    have hb : 0 ≤ (b:R) := by simpa only [Ring.intCast_zero] using (cast_le (R:=R) h)
    have eq : castMatrix (R:=R) (fun i j => b * f i * f j) =
        (fun i j => (b:R) * (f i:R) * (f j:R)) := by
      funext i j
      simp only [castMatrix,Ring.intCast_mul]
    rw [eq]
    exact Certificate.square (b:R) (fun i => (f i:R)) hb
  | sum u v hu hv =>
    rename_i M N
    have eq : castMatrix (R:=R) (fun i j => M i j + N i j) =
        (fun i j => castMatrix (R:=R) M i j + castMatrix (R:=R) N i j) := by
      funext i j
      simp only [castMatrix,Ring.intCast_add]
    rw [eq]
    exact Certificate.sum hu hv

theorem elimination_lift {l : List ρ} {M : ρ → ρ → Int} (c : Elimination l M) :
    Elimination l (castMatrix (R:=R) M) := by
  induction c with
  | terminal c => exact Elimination.terminal (square_lift c)
  | discard s d lower rest ih =>
    apply Elimination.discard _ _ _ ih
    · intro i j; unfold castMatrix; rw [s i j]
    · simpa only [castMatrix,Ring.intCast_zero] using (cast_le (R:=R) d)
    · intro i hi; simpa only [castMatrix,Ring.intCast_zero] using (cast_le (R:=R) (lower i hi))
  | pivot b scale s d w cross lower rest ih =>
    apply Elimination.pivot (fun i => (b i:R)) (scale:R) _ _ _ _ _ ih
    · intro i j; unfold castMatrix; rw [s i j]
    · simpa only [castMatrix,Ring.intCast_zero] using (cast_lt (R:=R) d)
    · simpa only [Ring.intCast_zero] using (cast_le (R:=R) w)
    · intro i hi; exact cast_le (R:=R) (cross i hi)
    · intro i hi j hj
      simpa only [castMatrix,Ring.intCast_add,Ring.intCast_mul] using (cast_le (R:=R) (lower i hi j hj))

theorem certified_integer_matrix_nonnegative {l : List ρ} {M : ρ → ρ → Int} (c : Elimination l M)
    (a : ρ → R) (ha : ∀ i, i ∈ l → 0 ≤ a i) : 0 ≤ form l a (castMatrix (R:=R) M) :=
  elimination_sound (elimination_lift c) a ha

#print axioms certified_integer_matrix_nonnegative
end W113.IntegerSchurLift
