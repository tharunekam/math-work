import SharpExtremizers
namespace E19Sharp

theorem unit_mass (xs : List Nat) (f : Nat → Nat) (distinct : xs.Nodup)
    (unit : ∀ a∈xs,f a≤1)
    (unique : ∀ a∈xs,∀ b∈xs,0<f a → 0<f b → a=b) : mass xs f≤1 := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    have h := List.nodup_cons.mp distinct
    by_cases z : f a=0
    · simp only [mass,z,Nat.zero_add]
      exact ih h.2 (fun b hb => unit b (by simp [hb]))
        (fun b hb d hd => unique b (by simp [hb]) d (by simp [hd]))
    · have head := unit a (by simp)
      have empty : mass xs f=0 := by
        rw [←mass_zero xs]
        apply mass_congr
        intro b hb
        by_cases zb : f b=0
        · exact zb
        · have eq := unique a (by simp) b (by simp [hb]) (by omega) (by omega)
          exact False.elim (h.1 (eq.symm ▸ hb))
      simp only [mass,empty,Nat.add_zero]
      exact head

/-- Ordinary graph coloring of a finite family of point masks. -/
def ProperOn {k : Nat} (points bs : List Nat) (c : Nat → Fin k) : Prop :=
  ∀ a∈bs,∀ b∈bs, a≠b → c a=c b →
    ∀ p∈points, ¬(a.testBit p=true ∧ b.testBit p=true)

theorem at_most_one_per_point {k : Nat} (points bs : List Nat) (c : Nat → Fin k)
    (distinct : bs.Nodup) (proper : ProperOn points bs c)
    (p : Nat) (hp : p∈points) (col : Fin k) :
    mass bs (fun b => if c b=col then bit b p else 0)≤1 := by
  apply unit_mass bs _ distinct
  · intro b _
    by_cases h : c b=col <;> cases t:b.testBit p <;> simp [bit,h,t]
  · intro a ha b hb va vb
    by_cases eq : a=b
    · exact eq
    · by_cases ac : c a=col
      · by_cases bc : c b=col
        · have aa : a.testBit p=true := by
            cases z:a.testBit p <;> simp_all [bit]
          have bb : b.testBit p=true := by
            cases z:b.testBit p <;> simp_all [bit]
          exact False.elim (proper a ha b hb eq (ac.trans bc.symm) p hp ⟨aa,bb⟩)
        · simp [bc] at vb
      · simp [ac] at va

theorem three_no_proper_eleven : ¬∃ c : Nat → Fin 11,
    ProperOn ((List.range 13).filter (· != 0)) (42::threeRows) c := by
  rintro ⟨c,h⟩
  exact three_no_eleven ⟨c,fun p hp col => at_most_one_per_point _ _ c (by decide +kernel) h p hp col⟩

theorem five_no_proper_eleven : ¬∃ c : Nat → Fin 11,
    ProperOn ((List.range 13).filter (· != 0)) (682::fiveRows) c := by
  rintro ⟨c,h⟩
  exact five_no_eleven ⟨c,fun p hp col => at_most_one_per_point _ _ c (by decide +kernel) h p hp col⟩
end E19Sharp
#print axioms E19Sharp.three_no_proper_eleven
#print axioms E19Sharp.five_no_proper_eleven
