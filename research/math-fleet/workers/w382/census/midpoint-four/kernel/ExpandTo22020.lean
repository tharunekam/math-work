import FourRankBase

namespace Erdos142Interval90.SparseMidpoint.FourSites
open Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree7350354798 : Cert := (.cap 30107053252617 [])
private theorem member7350354798 : ExtendsTo22 7350354798 :=
  covers_checked (by decide) tree7350354798 (by decide +kernel)

private def tree7350354803 : Cert := (.cap 30107053273091 [])
private theorem member7350354803 : ExtendsTo22 7350354803 :=
  covers_checked (by decide) tree7350354803 (by decide +kernel)

private def tree7350354839 : Cert := (.cap 30107053552129 [])
private theorem member7350354839 : ExtendsTo22 7350354839 :=
  covers_checked (by decide) tree7350354839 (by decide +kernel)

private def tree7350354843 : Cert := (.cap 30107053436931 [])
private theorem member7350354843 : ExtendsTo22 7350354843 :=
  covers_checked (by decide) tree7350354843 (by decide +kernel)

private def tree7350354845 : Cert := (.cap 30107053445185 [])
private theorem member7350354845 : ExtendsTo22 7350354845 :=
  covers_checked (by decide) tree7350354845 (by decide +kernel)

private def tree7350354855 : Cert := (.cap 30107053551653 [[2,16]])
private theorem member7350354855 : ExtendsTo22 7350354855 :=
  covers_checked (by decide) tree7350354855 (by decide +kernel)

private def tree7350354867 : Cert := (.cap 30107053551619 [])
private theorem member7350354867 : ExtendsTo22 7350354867 :=
  covers_checked (by decide) tree7350354867 (by decide +kernel)

private def tree7350354869 : Cert := (.cap 30107053552193 [[6,13]])
private theorem member7350354869 : ExtendsTo22 7350354869 :=
  covers_checked (by decide) tree7350354869 (by decide +kernel)

private def tree7350354870 : Cert := (.cap 30107053551625 [])
private theorem member7350354870 : ExtendsTo22 7350354870 :=
  covers_checked (by decide) tree7350354870 (by decide +kernel)

private def tree7351337911 : Cert := (.cap 30111080083457 [])
private theorem member7351337911 : ExtendsTo22 7351337911 :=
  covers_checked (by decide) tree7351337911 (by decide +kernel)

private def tree7351354215 : Cert := (.cap 30111146864641 [])
private theorem member7351354215 : ExtendsTo22 7351354215 :=
  covers_checked (by decide) tree7351354215 (by decide +kernel)

private def tree7351862199 : Cert := (.cap 30113227567105 [])
private theorem member7351862199 : ExtendsTo22 7351862199 :=
  covers_checked (by decide) tree7351862199 (by decide +kernel)

private def tree7351870359 : Cert := (.cap 30113260990993 [])
private theorem member7351870359 : ExtendsTo22 7351870359 :=
  covers_checked (by decide) tree7351870359 (by decide +kernel)

private def tree7352124343 : Cert := (.fork 0 (.cap 30114301308956 []) (.fork 2 (.cap 30114301308953 []) (.fork 3 (.cap 30114301308949 []) (.fork 4 (.cap 30114301308941 []) (.hit 30114301308957)))))
private theorem member7352124343 : ExtendsTo22 7352124343 :=
  covers_checked (by decide) tree7352124343 (by decide +kernel)

private def tree7365310647 : Cert := (.cap 30168312410436 [])
private theorem member7365310647 : ExtendsTo22 7365310647 :=
  covers_checked (by decide) tree7365310647 (by decide +kernel)

private def tree7365317303 : Cert := (.cap 30168339673352 [])
private theorem member7365317303 : ExtendsTo22 7365317303 :=
  covers_checked (by decide) tree7365317303 (by decide +kernel)

private def tree7365318839 : Cert := (.cap 30168345964808 [])
private theorem member7365318839 : ExtendsTo22 7365318839 :=
  covers_checked (by decide) tree7365318839 (by decide +kernel)

private def tree7365319223 : Cert := (.cap 30168347537672 [])
private theorem member7365319223 : ExtendsTo22 7365319223 :=
  covers_checked (by decide) tree7365319223 (by decide +kernel)

private def tree7365319227 : Cert := (.cap 30168347555082 [[3,10]])
private theorem member7365319227 : ExtendsTo22 7365319227 :=
  covers_checked (by decide) tree7365319227 (by decide +kernel)

private def tree7365319319 : Cert := (.cap 30168347930888 [])
private theorem member7365319319 : ExtendsTo22 7365319319 :=
  covers_checked (by decide) tree7365319319 (by decide +kernel)

private def tree7365386679 : Cert := (.cap 30169697579537 [[4,9]])
private theorem member7365386679 : ExtendsTo22 7365386679 :=
  covers_checked (by decide) tree7365386679 (by decide +kernel)

private def tree7365386715 : Cert := (.cap 30168623984653 [])
private theorem member7365386715 : ExtendsTo22 7365386715 :=
  covers_checked (by decide) tree7365386715 (by decide +kernel)

private def tree7365387165 : Cert := (.cap 30168625827969 [])
private theorem member7365387165 : ExtendsTo22 7365387165 :=
  covers_checked (by decide) tree7365387165 (by decide +kernel)

private def tree7365421239 : Cert := (.cap 30168765395713 [])
private theorem member7365421239 : ExtendsTo22 7365421239 :=
  covers_checked (by decide) tree7365421239 (by decide +kernel)

theorem expand020 : Every ExtendsTo22 suffix020 := by
  intro w listed
  simp only [suffix020,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact member7350354798
  · exact member7350354803
  · exact member7350354839
  · exact member7350354843
  · exact member7350354845
  · exact member7350354855
  · exact member7350354867
  · exact member7350354869
  · exact member7350354870
  · exact member7351337911
  · exact member7351354215
  · exact member7351862199
  · exact member7351870359
  · exact member7352124343
  · exact member7365310647
  · exact member7365317303
  · exact member7365318839
  · exact member7365319223
  · exact member7365319227
  · exact member7365319319
  · exact member7365386679
  · exact member7365386715
  · exact member7365387165
  · exact member7365421239

#print axioms expand020
end Erdos142Interval90.SparseMidpoint.FourSites
