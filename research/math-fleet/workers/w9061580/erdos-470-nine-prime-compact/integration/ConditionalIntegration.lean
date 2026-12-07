import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1

/-! Conditional composition of AndrewRegnier's two registered reductions. -/
namespace FangLowerSupportIntegration

open OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1 in
theorem six_to_nine (six : H1) (seven : H2) (eight : H3) (nine : H4) :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2.H3 :=
  OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1.main six seven eight nine

theorem multiples_of_three
    (large : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2.H1)
    (small : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2.H2)
    (six : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1.H1)
    (seven : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1.H2)
    (eight : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1.H3)
    (nine : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1.H4)
    (ten_to_thirteen : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2.H4) :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1.H1 :=
  OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2.main large small
    (six_to_nine six seven eight nine) ten_to_thirteen

end FangLowerSupportIntegration
