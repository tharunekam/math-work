module
prelude
public import ExactTarget
public import StrongFive

@[expose] public section
namespace Erdos1052.Force8191StrongCanonical

/-- The strengthened statement directly entails the original registered H1. -/
theorem impliesRegistered (strong : Statement) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro n hn hs ha _ he h13 h127 h163 h1303 h3301 h3361 hsmall
  have p41 : Nat.Prime 41 := by decide +kernel
  have h41 : 41 ∣ n := Nat.dvd_trans (by decide : 41 ∣ 41^2) (((hs 41).mpr rfl).2.2)
  have h := Nat.le_of_dvd (p41.factorization_pos_of_dvd hn.2.ne' h41) he
  exact strong n hn hs ha (by omega) h13 h127 h163 h1303 h3301 h3361 hsmall

end Erdos1052.Force8191StrongCanonical
#print axioms Erdos1052.Force8191StrongCanonical.impliesRegistered
