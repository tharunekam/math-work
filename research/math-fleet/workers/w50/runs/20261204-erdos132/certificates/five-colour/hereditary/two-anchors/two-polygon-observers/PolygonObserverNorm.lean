import PolygonObserverOutcome
namespace Erdos132.PolygonObserverIdentity

theorem oldProduct_zero (t : ℝ) (f : P→P) (L : List P)
    (root : ∃l∈L,value t (f l)=0) : value t (oldProduct f L)=0 := by
  induction L with
  | nil => simp at root
  | cons a L ih =>
    obtain ⟨l,hm,eq⟩:=root
    rcases List.mem_cons.mp hm with e|mem
    · subst l;rw [oldProduct,mul_value,eq,zero_mul]
    · rw [oldProduct,mul_value,ih ⟨l,mem,eq⟩,mul_zero]

theorem actual_roots (hex : Bool) (i j k : Nat) (t : ℝ)
    (initial : value t (frame hex i j k).first=0)
    (chords : ∀w∈(frame hex i j k).remaining,∃l∈labels hex,value t ((frame hex i j k).spoke w l)=0) :
    ∀p∈(problem hex i j k).2,value t p=0 := by
  intro p hp
  change p∈(frame hex i j k).first :: _ at hp
  rcases List.mem_cons.mp hp with ep|other
  · simpa [ep] using initial
  · obtain ⟨w,hw,rfl⟩:=List.mem_map.mp other
    exact oldProduct_zero t _ _ (chords w hw)

theorem norm_dichotomy {hex : Bool} {i j k : Nat} {t : ℝ}
    (eq : value t (problem hex i j k).1=0) :
    value t (frame hex i j k).normNumerator=0 ∨
    value t (frame hex i j k).normNumerator=value t (frame hex i j k).denominatorSquared := by
  change value t (mul (minus _ _) _)=0 at eq
  rw [mul_value,minus,plus_value,scale_value] at eq
  rcases mul_eq_zero.mp eq with first|second
  · right
    norm_num at first
    linarith
  · exact Or.inl second

theorem square_norm (t : ℝ) (i j k : Fin 6)
    (initial : value t (frame false i j k).first=0)
    (observed : ∀w∈(frame false i j k).remaining,∃l∈labels false,value t ((frame false i j k).spoke w l)=0) :
    value t (frame false i j k).normNumerator=0 ∨
    value t (frame false i j k).normNumerator=value t (frame false i j k).denominatorSquared :=
  norm_dichotomy (square_identity i j k t (actual_roots _ _ _ _ t initial observed))

theorem hexagon_norm (t : ℝ) (i j k : Fin 9)
    (initial : value t (frame true i j k).first=0)
    (observed : ∀w∈(frame true i j k).remaining,∃l∈labels true,value t ((frame true i j k).spoke w l)=0) :
    value t (frame true i j k).normNumerator=0 ∨
    value t (frame true i j k).normNumerator=value t (frame true i j k).denominatorSquared :=
  norm_dichotomy (hexagon_identity i j k t (actual_roots _ _ _ _ t initial observed))

end Erdos132.PolygonObserverIdentity
#print axioms Erdos132.PolygonObserverIdentity.square_norm
#print axioms Erdos132.PolygonObserverIdentity.hexagon_norm
