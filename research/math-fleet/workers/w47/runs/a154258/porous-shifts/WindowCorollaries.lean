module

prelude
public import SumBands
public import Init.Omega
import Init.RCases

@[expose] public section
namespace A154258.Porosity

/-- The local-window hypothesis H≤Y can be removed at a factor of two by
applying the result on the upper half of an arbitrary window. -/
theorem large_complement_any_window {f g : Nat → Nat} (hf : Doubles f) (hg : Doubles g)
    (Y H : Nat) (hsize : 8192 ≤ H) :
    ∃ a, Y ≤ a ∧ a+H/8192 ≤ Y+H ∧
      ∀ n, a ≤ n → n ≤ a+H/8192 → ∀ p i j, p+f i+g j=n → H/8192 < p := by
  let h := H/2
  let y := Y+H-h
  have hbase : 4096 ≤ h := by dsimp [h]; omega
  have hlocal : h ≤ y := by dsimp [y,h]; omega
  have hy : Y ≤ y := by dsimp [y,h]; omega
  have hend : y+h=Y+H := by dsimp [y,h]; omega
  have divs : h/4096=H/8192 := by
    change H/2/4096=H/8192
    exact Nat.div_div_eq_div_mul _ _ _
  obtain ⟨a,ha,ht,hw⟩ := large_complement_interval hf hg y h hbase hlocal
  rw [divs] at ht hw
  rw [hend] at ht
  exact ⟨a,Nat.le_trans hy ha,ht,hw⟩

/-- On a fixed positive fraction of every dyadic interval, the first
summand is also a fixed positive fraction of the input itself. -/
theorem dyadic_relative_interval {f g : Nat → Nat} (hf : Doubles f) (hg : Doubles g)
    (X : Nat) (large : 4096 ≤ X) :
    ∃ a, X ≤ a ∧ a+X/4096 ≤ 2*X ∧ ∀ n, a ≤ n → n ≤ a+X/4096 →
      ∀ p i j, p+f i+g j=n → n < 8192*p := by
  obtain ⟨a,ha,hend,hw⟩ := large_complement_interval hf hg X X large (Nat.le_refl X)
  refine ⟨a,ha,by omega,?_⟩
  intro n hn hhi p i j he
  have hp := hw n hn hhi p i j he
  omega

end A154258.Porosity

#print axioms A154258.Porosity.large_complement_any_window
#print axioms A154258.Porosity.dyadic_relative_interval
