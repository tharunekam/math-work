import PrefixPilotCore

namespace WilsonPrefixKernel

theorem kernel_sanity :
    sortFuel 16 [5, 1, 3, 2, 4] = [1, 2, 3, 4, 5] ∧
    clearPower 2 10 24 = 3 ∧
    check 1 1 1 2 [] [] [2] = true := by
  decide +kernel

#print axioms kernel_sanity
end WilsonPrefixKernel
