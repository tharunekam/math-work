import SixBits
namespace W386SixCover

def depth3 (a b : Point) := Data.depth3 (pair a b)
def depth4 (a b : Point) := Data.depth4 (pair a b)
def depth5 (a b : Point) := Data.depth5 (pair a b)

private def depthBad (a b c : Point) :=
  (no a b c &&& negWord (depth3 b c)) |||
  (depth3 a b &&& no a b c &&& negWord (depth4 b c)) |||
  (depth4 a b &&& no a b c &&& negWord (depth5 b c)) |||
  (depth5 a b &&& no a b c)

private theorem depthOK : ∀ a b : Point, a < b → ∀ c : Point, b < c → depthBad a b c = 0 := by decide +kernel

private theorem depthRules (i : Model) {a b c : Point} (ab : a < b) (bc : b < c) (neg : model i a b c = false) :
    (depth3 b c).testBit i = true ∧
    ((depth3 a b).testBit i = true → (depth4 b c).testBit i = true) ∧
    ((depth4 a b).testBit i = true → (depth5 b c).testBit i = true) ∧
    (depth5 a b).testBit i = false := by
  have z := congrArg (fun w : Nat => w.testBit i) (depthOK a b ab c bc)
  unfold model at neg
  simp only [depthBad,no,Nat.testBit_or,Nat.testBit_and,test_negWord,Nat.zero_testBit,neg,
    Bool.not_false,Bool.true_and,Bool.and_true,Bool.or_eq_false_iff,Bool.not_eq_false'] at z
  obtain ⟨⟨⟨u,v⟩,w⟩,t⟩ := z
  exact ⟨u,fun h => by simpa [h] using v,fun h => by simpa [h] using w,t⟩

theorem noNegativeSix (i : Model) {a b c d e f : Point} (ab : a < b) (bc : b < c)
    (cd : c < d) (de : d < e) (ef : e < f) (x : model i a b c = false)
    (y : model i b c d = false) (z : model i c d e = false) (w : model i d e f = false) : False := by
  have s := (depthRules i ab bc x).1
  have t := (depthRules i bc cd y).2.1 s
  have u := (depthRules i cd de z).2.2.1 t
  have v := (depthRules i de ef w).2.2.2
  simp [u] at v
end W386SixCover
