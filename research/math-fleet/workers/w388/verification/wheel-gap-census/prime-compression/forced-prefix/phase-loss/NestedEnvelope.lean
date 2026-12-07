import BoundedPhaseLoss

/-! Exact optimization under nested prescriptions of the genuine prime rows. -/
namespace WheelPrefix
open WheelAdmissible

def ExtendsRows (u : ℕ) (d b : ℕ → ℕ) : Prop :=
  ∀ p ≤ u, p.Prime → d p ≡ b p [MOD p]

theorem pinnedY_spec (u x : ℕ) (b : ℕ → ℕ) :
    PhaseCover u x (pinnedY u x b) b ∧
    ∀ {H : ℕ}, PhaseCover u x H b → H ≤ pinnedY u x b := by
  have bounded : BddAbove {H : ℕ | PhaseCover u x H b} := by
    refine ⟨primorial x,?_⟩
    rintro H ⟨a,_,cover⟩
    exact (Erdos687.lt_primorial_of_isCoveredByResidues
      (show Green46.IsCoveredByResidues x H from ⟨a,cover⟩)).le
  have empty : PhaseCover u x 0 b := by
    refine ⟨b,fun _ _ _ => Nat.ModEq.rfl,?_⟩
    intro n hn
    have ends := Finset.mem_Icc.mp hn
    omega
  exact ⟨Nat.sSup_mem (s:={H : ℕ | PhaseCover u x H b}) ⟨0,empty⟩ bounded,
    fun {_} h => le_csSup bounded h⟩

theorem forget_intermediate {u v x H : ℕ} {b d : ℕ → ℕ} (uv : u≤v)
    (agree : ExtendsRows u d b) (later : PhaseCover v x H d) : PhaseCover u x H b := by
  obtain ⟨a,fixed,cover⟩ := later
  exact ⟨a,fun p hu hp => (fixed p (hu.trans uv) hp).trans (agree p hu hp),cover⟩

/-- The earlier optimum is attained by at least one later phase extending the
old prescription, and dominates all such later phases. -/
theorem nested_envelope {u v x : ℕ} (uv : u≤v) (b : ℕ → ℕ) :
    (∀ d : ℕ → ℕ, ExtendsRows u d b → pinnedY v x d ≤ pinnedY u x b) ∧
      ∃ d : ℕ → ℕ, ExtendsRows u d b ∧ pinnedY v x d = pinnedY u x b := by
  have upper (d : ℕ → ℕ) (agree : ExtendsRows u d b) : pinnedY v x d ≤ pinnedY u x b :=
    (pinnedY_spec u x b).2 (forget_intermediate uv agree (pinnedY_spec v x d).1)
  refine ⟨upper,?_⟩
  obtain ⟨a,agree,cover⟩ := (pinnedY_spec u x b).1
  have later : PhaseCover v x (pinnedY u x b) a :=
    ⟨a,fun _ _ _ => Nat.ModEq.rfl,cover⟩
  exact ⟨a,agree,Nat.le_antisymm (upper a agree) ((pinnedY_spec v x a).2 later)⟩

/-- The empty prescription gives exactly the registered unrestricted height. -/
theorem unrestricted_phase (x : ℕ) (b : ℕ → ℕ) : pinnedY 0 x b = Erdos687.Y x := by
  change sSup {H : ℕ | PhaseCover 0 x H b} = sSup {H : ℕ | Green46.IsCoveredByResidues x H}
  congr 1
  ext H
  constructor
  · rintro ⟨a,_,cover⟩
    exact ⟨a,cover⟩
  · rintro ⟨a,cover⟩
    refine ⟨a,?_,cover⟩
    intro p small prime
    have positive := prime.pos
    omega

#print axioms pinnedY_spec
#print axioms forget_intermediate
#print axioms nested_envelope
#print axioms unrestricted_phase
end WheelPrefix
