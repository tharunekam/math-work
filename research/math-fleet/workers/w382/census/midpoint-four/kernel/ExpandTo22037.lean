import FourRankBase

namespace Erdos142Interval90.SparseMidpoint.FourSites
open Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree7969290423 : Cert := (.cap 32642213572900 [])
private theorem member7969290423 : ExtendsTo22 7969290423 :=
  covers_checked (by decide) tree7969290423 (by decide +kernel)

private def tree7969297079 : Cert := (.cap 32642240835852 [])
private theorem member7969297079 : ExtendsTo22 7969297079 :=
  covers_checked (by decide) tree7969297079 (by decide +kernel)

private def tree7969298615 : Cert := (.cap 32642247127308 [])
private theorem member7969298615 : ExtendsTo22 7969298615 :=
  covers_checked (by decide) tree7969298615 (by decide +kernel)

private def tree7969298999 : Cert := (.fork 2 (.cap 32642248700200 []) (.fork 3 (.cap 32642248700196 []) (.fork 5 (.cap 32642248700172 []) (.fork 8 (.cap 32642248699948 []) (.hit 32642248700204)))))
private theorem member7969298999 : ExtendsTo22 7969298999 :=
  covers_checked (by decide) tree7969298999 (by decide +kernel)

private def tree7969299003 : Cert := (.fork 1 (.fork 2 (.cap 32642248717600 []) (.fork 5 (.cap 32642248717572 []) (.fork 8 (.cap 32642248717348 []) (.fork 10 (.cap 32642248716580 []) (.hit 32642248717604))))) (.fork 2 (.fork 5 (.cap 32642248717570 []) (.fork 8 (.cap 32642248717346 []) (.fork 10 (.cap 32642248716578 []) (.hit 32642248717602)))) (.fork 5 (.fork 8 (.cap 32642248717318 []) (.fork 10 (.cap 32642248716550 []) (.hit 32642248717574))) (.fork 8 (.fork 10 (.cap 32642248716326 []) (.hit 32642248717350)) (.hit 32642248716582)))))
private theorem member7969299003 : ExtendsTo22 7969299003 :=
  covers_checked (by decide) tree7969299003 (by decide +kernel)

private def tree7969299095 : Cert := (.cap 32642249093388 [])
private theorem member7969299095 : ExtendsTo22 7969299095 :=
  covers_checked (by decide) tree7969299095 (by decide +kernel)

private def tree7969366455 : Cert := (.cap 32643598741524 [])
private theorem member7969366455 : ExtendsTo22 7969366455 :=
  covers_checked (by decide) tree7969366455 (by decide +kernel)

private def tree7969366491 : Cert := (.cap 32642525149188 [])
private theorem member7969366491 : ExtendsTo22 7969366491 :=
  covers_checked (by decide) tree7969366491 (by decide +kernel)

private def tree7969366941 : Cert := (.cap 32642526990469 [])
private theorem member7969366941 : ExtendsTo22 7969366941 :=
  covers_checked (by decide) tree7969366941 (by decide +kernel)

private def tree7969401015 : Cert := (.cap 32642666557700 [])
private theorem member7969401015 : ExtendsTo22 7969401015 :=
  covers_checked (by decide) tree7969401015 (by decide +kernel)

private def tree7969401069 : Cert := (.cap 32642666778884 [])
private theorem member7969401069 : ExtendsTo22 7969401069 :=
  covers_checked (by decide) tree7969401069 (by decide +kernel)

private def tree7969403099 : Cert := (.cap 32677034834180 [[2,35]])
private theorem member7969403099 : ExtendsTo22 7969403099 :=
  covers_checked (by decide) tree7969403099 (by decide +kernel)

private def tree7969419483 : Cert := (.cap 32642742204708 [[2,5,8,11]])
private theorem member7969419483 : ExtendsTo22 7969419483 :=
  covers_checked (by decide) tree7969419483 (by decide +kernel)

private def tree7969497527 : Cert := (.cap 32643598742016 [])
private theorem member7969497527 : ExtendsTo22 7969497527 :=
  covers_checked (by decide) tree7969497527 (by decide +kernel)

private def tree7969595831 : Cert := (.cap 32643598741504 [])
private theorem member7969595831 : ExtendsTo22 7969595831 :=
  covers_checked (by decide) tree7969595831 (by decide +kernel)

private def tree7969612215 : Cert := (.cap 32643598741537 [])
private theorem member7969612215 : ExtendsTo22 7969612215 :=
  covers_checked (by decide) tree7969612215 (by decide +kernel)

private def tree7969620407 : Cert := (.cap 32645746225152 [])
private theorem member7969620407 : ExtendsTo22 7969620407 :=
  covers_checked (by decide) tree7969620407 (by decide +kernel)

private def tree7969620443 : Cert := (.cap 32645712820224 [])
private theorem member7969620443 : ExtendsTo22 7969620443 :=
  covers_checked (by decide) tree7969620443 (by decide +kernel)

private def tree7969628343 : Cert := (.cap 32643598741760 [])
private theorem member7969628343 : ExtendsTo22 7969628343 :=
  covers_checked (by decide) tree7969628343 (by decide +kernel)

private def tree7969628379 : Cert := (.cap 32643597842688 [])
private theorem member7969628379 : ExtendsTo22 7969628379 :=
  covers_checked (by decide) tree7969628379 (by decide +kernel)

private def tree7969628391 : Cert := (.cap 32643597890820 [])
private theorem member7969628391 : ExtendsTo22 7969628391 :=
  covers_checked (by decide) tree7969628391 (by decide +kernel)

private def tree7969628397 : Cert := (.cap 32643597917445 [[2,10],[8,11]])
private theorem member7969628397 : ExtendsTo22 7969628397 :=
  covers_checked (by decide) tree7969628397 (by decide +kernel)

private def tree7969628471 : Cert := (.cap 32643598742048 [])
private theorem member7969628471 : ExtendsTo22 7969628471 :=
  covers_checked (by decide) tree7969628471 (by decide +kernel)

private def tree7969628519 : Cert := (.cap 32643598413860 [])
private theorem member7969628519 : ExtendsTo22 7969628519 :=
  covers_checked (by decide) tree7969628519 (by decide +kernel)

theorem expand037 : Every ExtendsTo22 suffix037 := by
  intro w listed
  simp only [suffix037,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact member7969290423
  · exact member7969297079
  · exact member7969298615
  · exact member7969298999
  · exact member7969299003
  · exact member7969299095
  · exact member7969366455
  · exact member7969366491
  · exact member7969366941
  · exact member7969401015
  · exact member7969401069
  · exact member7969403099
  · exact member7969419483
  · exact member7969497527
  · exact member7969595831
  · exact member7969612215
  · exact member7969620407
  · exact member7969620443
  · exact member7969628343
  · exact member7969628379
  · exact member7969628391
  · exact member7969628397
  · exact member7969628471
  · exact member7969628519

#print axioms expand037
end Erdos142Interval90.SparseMidpoint.FourSites
