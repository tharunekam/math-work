import FourRankBase

namespace Erdos142Interval90.SparseMidpoint.FourSites
open Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree7969882587 : Cert := (.cap 32645712820228 [])
private theorem member7969882587 : ExtendsTo22 7969882587 :=
  covers_checked (by decide) tree7969882587 (by decide +kernel)

private def tree7969886427 : Cert := (.cap 32644654807300 [])
private theorem member7969886427 : ExtendsTo22 7969886427 :=
  covers_checked (by decide) tree7969886427 (by decide +kernel)

private def tree7969886567 : Cert := (.cap 32644655378460 [])
private theorem member7969886567 : ExtendsTo22 7969886567 :=
  covers_checked (by decide) tree7969886567 (by decide +kernel)

private def tree7969886571 : Cert := (.cap 32644655395076 [])
private theorem member7969886571 : ExtendsTo22 7969886571 :=
  covers_checked (by decide) tree7969886571 (by decide +kernel)

private def tree7969886573 : Cert := (.cap 32644655403012 [])
private theorem member7969886573 : ExtendsTo22 7969886573 :=
  covers_checked (by decide) tree7969886573 (by decide +kernel)

private def tree7969886574 : Cert := (.cap 32644655407108 [])
private theorem member7969886574 : ExtendsTo22 7969886574 :=
  covers_checked (by decide) tree7969886574 (by decide +kernel)

private def tree7969886667 : Cert := (.cap 32644655791364 [[2,10]])
private theorem member7969886667 : ExtendsTo22 7969886667 :=
  covers_checked (by decide) tree7969886667 (by decide +kernel)

private def tree7969886682 : Cert := (.cap 32644655851780 [])
private theorem member7969886682 : ExtendsTo22 7969886682 :=
  covers_checked (by decide) tree7969886682 (by decide +kernel)

private def tree7969888311 : Cert := (.cap 32644662522676 [[4,8],[2,9]])
private theorem member7969888311 : ExtendsTo22 7969888311 :=
  covers_checked (by decide) tree7969888311 (by decide +kernel)

private def tree7969888359 : Cert := (.cap 32644662718492 [])
private theorem member7969888359 : ExtendsTo22 7969888359 :=
  covers_checked (by decide) tree7969888359 (by decide +kernel)

private def tree7969888371 : Cert := (.cap 32644662767638 [])
private theorem member7969888371 : ExtendsTo22 7969888371 :=
  covers_checked (by decide) tree7969888371 (by decide +kernel)

private def tree7969888374 : Cert := (.cap 32644662779924 [])
private theorem member7969888374 : ExtendsTo22 7969888374 :=
  covers_checked (by decide) tree7969888374 (by decide +kernel)

private def tree7969917111 : Cert := (.cap 32644780486918 [])
private theorem member7969917111 : ExtendsTo22 7969917111 :=
  covers_checked (by decide) tree7969917111 (by decide +kernel)

private def tree7969919195 : Cert := (.cap 32644789025028 [])
private theorem member7969919195 : ExtendsTo22 7969919195 :=
  covers_checked (by decide) tree7969919195 (by decide +kernel)

private def tree7969921079 : Cert := (.fork 2 (.fork 5 (.fork 1 (.cap 32644796740480 []) (.fork 7 (.cap 32644796740354 []) (.fork 8 (.cap 32644796740226 []) (.fork 9 (.cap 32644796739970 []) (.hit 32644796740482))))) (.fork 1 (.cap 32644796740000 []) (.fork 7 (.cap 32644796739874 []) (.fork 8 (.cap 32644796739746 []) (.hit 32644796740002))))) (.fork 1 (.cap 32644796739876 []) (.fork 5 (.cap 32644796739846 []) (.fork 8 (.cap 32644796739622 []) (.hit 32644796739878)))))
private theorem member7969921079 : ExtendsTo22 7969921079 :=
  covers_checked (by decide) tree7969921079 (by decide +kernel)

private def tree7969921203 : Cert := (.cap 32644797247750 [])
private theorem member7969921203 : ExtendsTo22 7969921203 :=
  covers_checked (by decide) tree7969921203 (by decide +kernel)

private def tree7969935579 : Cert := (.cap 32644856133892 [])
private theorem member7969935579 : ExtendsTo22 7969935579 :=
  covers_checked (by decide) tree7969935579 (by decide +kernel)

private def tree7969937463 : Cert := (.cap 32644863849252 [[2,9]])
private theorem member7969937463 : ExtendsTo22 7969937463 :=
  covers_checked (by decide) tree7969937463 (by decide +kernel)

private def tree7969937973 : Cert := (.cap 32644865938212 [[2,9]])
private theorem member7969937973 : ExtendsTo22 7969937973 :=
  covers_checked (by decide) tree7969937973 (by decide +kernel)

private def tree7970013623 : Cert := (.cap 32645712670728 [])
private theorem member7970013623 : ExtendsTo22 7970013623 :=
  covers_checked (by decide) tree7970013623 (by decide +kernel)

private def tree7970013659 : Cert := (.cap 32645712820226 [])
private theorem member7970013659 : ExtendsTo22 7970013659 :=
  covers_checked (by decide) tree7970013659 (by decide +kernel)

private def tree7970014621 : Cert := (.cap 32645179889665 [])
private theorem member7970014621 : ExtendsTo22 7970014621 :=
  covers_checked (by decide) tree7970014621 (by decide +kernel)

private def tree7970064092 : Cert := (.cap 32645382523136 [])
private theorem member7970064092 : ExtendsTo22 7970064092 :=
  covers_checked (by decide) tree7970064092 (by decide +kernel)

private def tree7970078903 : Cert := (.cap 32645443187464 [])
private theorem member7970078903 : ExtendsTo22 7970078903 :=
  covers_checked (by decide) tree7970078903 (by decide +kernel)

theorem expand039 : Every ExtendsTo22 suffix039 := by
  intro w listed
  simp only [suffix039,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact member7969882587
  · exact member7969886427
  · exact member7969886567
  · exact member7969886571
  · exact member7969886573
  · exact member7969886574
  · exact member7969886667
  · exact member7969886682
  · exact member7969888311
  · exact member7969888359
  · exact member7969888371
  · exact member7969888374
  · exact member7969917111
  · exact member7969919195
  · exact member7969921079
  · exact member7969921203
  · exact member7969935579
  · exact member7969937463
  · exact member7969937973
  · exact member7970013623
  · exact member7970013659
  · exact member7970014621
  · exact member7970064092
  · exact member7970078903

#print axioms expand039
end Erdos142Interval90.SparseMidpoint.FourSites
