import FourRankBase

namespace Erdos142Interval90.SparseMidpoint.FourSites
open Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree7736240183 : Cert := (.cap 31687639789954 [])
private theorem member7736240183 : ExtendsTo22 7736240183 :=
  covers_checked (by decide) tree7736240183 (by decide +kernel)

private def tree7738612283 : Cert := (.cap 31697355912596 [[2,7],[4,8]])
private theorem member7738612283 : ExtendsTo22 7738612283 :=
  covers_checked (by decide) tree7738612283 (by decide +kernel)

private def tree7742910683 : Cert := (.cap 31714962159632 [])
private theorem member7742910683 : ExtendsTo22 7742910683 :=
  covers_checked (by decide) tree7742910683 (by decide +kernel)

private def tree7743105243 : Cert := (.cap 31715759075344 [])
private theorem member7743105243 : ExtendsTo22 7743105243 :=
  covers_checked (by decide) tree7743105243 (by decide +kernel)

private def tree7743168731 : Cert := (.cap 31716019124240 [])
private theorem member7743168731 : ExtendsTo22 7743168731 :=
  covers_checked (by decide) tree7743168731 (by decide +kernel)

private def tree7743170711 : Cert := (.cap 31716027232530 [])
private theorem member7743170711 : ExtendsTo22 7743170711 :=
  covers_checked (by decide) tree7743170711 (by decide +kernel)

private def tree7743170715 : Cert := (.cap 31716027248912 [])
private theorem member7743170715 : ExtendsTo22 7743170715 :=
  covers_checked (by decide) tree7743170715 (by decide +kernel)

private def tree7743170717 : Cert := (.cap 31716027257232 [])
private theorem member7743170717 : ExtendsTo22 7743170717 :=
  covers_checked (by decide) tree7743170717 (by decide +kernel)

private def tree7743170765 : Cert := (.cap 31716027454608 [])
private theorem member7743170765 : ExtendsTo22 7743170765 :=
  covers_checked (by decide) tree7743170765 (by decide +kernel)

private def tree7743170777 : Cert := (.fork 0 (.cap 31716027503760 []) (.fork 4 (.cap 31716027503745 []) (.fork 7 (.cap 31716027503633 []) (.fork 10 (.cap 31716027502737 []) (.hit 31716027503761)))))
private theorem member7743170777 : ExtendsTo22 7743170777 :=
  covers_checked (by decide) tree7743170777 (by decide +kernel)

private def tree7743170780 : Cert := (.cap 31716027516048 [])
private theorem member7743170780 : ExtendsTo22 7743170780 :=
  covers_checked (by decide) tree7743170780 (by decide +kernel)

private def tree7744071863 : Cert := (.cap 31719718351106 [])
private theorem member7744071863 : ExtendsTo22 7744071863 :=
  covers_checked (by decide) tree7744071863 (by decide +kernel)

private def tree7744104503 : Cert := (.cap 31719852044674 [])
private theorem member7744104503 : ExtendsTo22 7744104503 :=
  covers_checked (by decide) tree7744104503 (by decide +kernel)

private def tree7744104507 : Cert := (.fork 7 (.fork 0 (.cap 31719852061954 []) (.fork 1 (.cap 31719852061953 []) (.fork 8 (.cap 31719852061699 []) (.fork 10 (.cap 31719852060931 []) (.hit 31719852061955))))) (.fork 0 (.cap 31719852061058 []) (.fork 1 (.cap 31719852061057 []) (.fork 8 (.cap 31719852060803 []) (.hit 31719852061059)))))
private theorem member7744104507 : ExtendsTo22 7744104507 :=
  covers_checked (by decide) tree7744104507 (by decide +kernel)

private def tree7751524791 : Cert := (.cap 31750245543936 [])
private theorem member7751524791 : ExtendsTo22 7751524791 :=
  covers_checked (by decide) tree7751524791 (by decide +kernel)

private def tree7751557559 : Cert := (.cap 31750379761664 [])
private theorem member7751557559 : ExtendsTo22 7751557559 :=
  covers_checked (by decide) tree7751557559 (by decide +kernel)

private def tree7751975351 : Cert := (.cap 31752091037706 [])
private theorem member7751975351 : ExtendsTo22 7751975351 :=
  covers_checked (by decide) tree7751975351 (by decide +kernel)

private def tree7751975387 : Cert := (.cap 31752091187202 [])
private theorem member7751975387 : ExtendsTo22 7751975387 :=
  covers_checked (by decide) tree7751975387 (by decide +kernel)

private def tree7751975790 : Cert := (.cap 31752092836866 [])
private theorem member7751975790 : ExtendsTo22 7751975790 :=
  covers_checked (by decide) tree7751975790 (by decide +kernel)

private def tree7752040887 : Cert := (.cap 31752359473154 [])
private theorem member7752040887 : ExtendsTo22 7752040887 :=
  covers_checked (by decide) tree7752040887 (by decide +kernel)

private def tree7752040923 : Cert := (.cap 31752359620608 [])
private theorem member7752040923 : ExtendsTo22 7752040923 :=
  covers_checked (by decide) tree7752040923 (by decide +kernel)

private def tree7752045018 : Cert := (.cap 31752376393984 [])
private theorem member7752045018 : ExtendsTo22 7752045018 :=
  covers_checked (by decide) tree7752045018 (by decide +kernel)

private def tree7752589751 : Cert := (.cap 31754607620128 [])
private theorem member7752589751 : ExtendsTo22 7752589751 :=
  covers_checked (by decide) tree7752589751 (by decide +kernel)

private def tree7754106171 : Cert := (.cap 31760818877536 [])
private theorem member7754106171 : ExtendsTo22 7754106171 :=
  covers_checked (by decide) tree7754106171 (by decide +kernel)

theorem expand028 : Every ExtendsTo22 suffix028 := by
  intro w listed
  simp only [suffix028,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact member7736240183
  · exact member7738612283
  · exact member7742910683
  · exact member7743105243
  · exact member7743168731
  · exact member7743170711
  · exact member7743170715
  · exact member7743170717
  · exact member7743170765
  · exact member7743170777
  · exact member7743170780
  · exact member7744071863
  · exact member7744104503
  · exact member7744104507
  · exact member7751524791
  · exact member7751557559
  · exact member7751975351
  · exact member7751975387
  · exact member7751975790
  · exact member7752040887
  · exact member7752040923
  · exact member7752045018
  · exact member7752589751
  · exact member7754106171

#print axioms expand028
end Erdos142Interval90.SparseMidpoint.FourSites
