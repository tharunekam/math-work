import SierpinskiSharpCardinalityDualCore
import SierpinskiSharpCardinalityDualGroup00
import SierpinskiSharpCardinalityDualGroup01
import SierpinskiSharpCardinalityDualGroup02
import SierpinskiSharpCardinalityDualGroup03
import SierpinskiSharpCardinalityDualGroup04
import SierpinskiSharpCardinalityDualGroup05
import SierpinskiSharpCardinalityDualGroup06
import SierpinskiSharpCardinalityDualGroup07
import SierpinskiSharpCardinalityDualGroup08
import SierpinskiSharpCardinalityDualGroup09

namespace SierpinskiSharpCardinalityDual

private theorem all_widths (w : Nat) (small : 0 < w) (high : w≤2369) : widthCheck w=true := by
  apply block_gives_width small high
  generalize h : (w-1)/32=i
  have lo : i≤74 := by omega
  interval_cases i <;> first
    | exact block0
    | exact block1
    | exact block2
    | exact block3
    | exact block4
    | exact block5
    | exact block6
    | exact block7
    | exact block8
    | exact block9
    | exact block10
    | exact block11
    | exact block12
    | exact block13
    | exact block14
    | exact block15
    | exact block16
    | exact block17
    | exact block18
    | exact block19
    | exact block20
    | exact block21
    | exact block22
    | exact block23
    | exact block24
    | exact block25
    | exact block26
    | exact block27
    | exact block28
    | exact block29
    | exact block30
    | exact block31
    | exact block32
    | exact block33
    | exact block34
    | exact block35
    | exact block36
    | exact block37
    | exact block38
    | exact block39
    | exact block40
    | exact block41
    | exact block42
    | exact block43
    | exact block44
    | exact block45
    | exact block46
    | exact block47
    | exact block48
    | exact block49
    | exact block50
    | exact block51
    | exact block52
    | exact block53
    | exact block54
    | exact block55
    | exact block56
    | exact block57
    | exact block58
    | exact block59
    | exact block60
    | exact block61
    | exact block62
    | exact block63
    | exact block64
    | exact block65
    | exact block66
    | exact block67
    | exact block68
    | exact block69
    | exact block70
    | exact block71
    | exact block72
    | exact block73
    | exact block74

def Covers (lo : Nat) (bank : Finset Triple) : Prop :=
  ∀ p, lo < p → p≤10^17 → p%278460=1 → passes p=true →
    ∃ t ∈ bank, 5*t.1*t.2.1 ∣ p+t.2.2

def Valid (bank : Finset Triple) : Prop :=
  ∀ t ∈ bank, 0 < t.1 ∧ 0 < t.2.1 ∧ t.2.2 ∣ 5*t.1^2*t.2.1+1 ∧ 5*t.1*t.2.1≤11845

theorem full_lower {bank : Finset Triple} (valid : Valid bank) (cover : Covers 1 bank) :
    419≤bank.card := by
  have bound := lower_from_checks admissible (fun _ h => (Bool.and_eq_true_iff.mp h).1) all_widths bank valid 1 cover
  rw [total.1] at bound
  omega

theorem registered_lower {bank : Finset Triple} (valid : Valid bank) (cover : Covers (10^15) bank) :
    417≤bank.card := by
  have bound := lower_from_checks registered_admissible (fun _ h => (Bool.and_eq_true_iff.mp h).2) all_widths bank valid (10^15) cover
  rw [total.2] at bound
  omega

#print axioms full_lower
#print axioms registered_lower

end SierpinskiSharpCardinalityDual
