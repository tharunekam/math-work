import FourRankBase

namespace Erdos142Interval90.SparseMidpoint.FourSites
open Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree3965388654 : Cert := (.cap 16242231926792 [])
private theorem member3965388654 : ExtendsTo22 3965388654 :=
  covers_checked (by decide) tree3965388654 (by decide +kernel)

private def tree3965420215 : Cert := (.cap 16242361200918 [[4,8]])
private theorem member3965420215 : ExtendsTo22 3965420215 :=
  covers_checked (by decide) tree3965420215 (by decide +kernel)

private def tree3965420263 : Cert := (.cap 16242361397278 [[1,2,3,4]])
private theorem member3965420263 : ExtendsTo22 3965420263 :=
  covers_checked (by decide) tree3965420263 (by decide +kernel)

private def tree3965421262 : Cert := (.cap 16242365489216 [])
private theorem member3965421262 : ExtendsTo22 3965421262 :=
  covers_checked (by decide) tree3965421262 (by decide +kernel)

private def tree3974252343 : Cert := (.cap 16278537597010 [])
private theorem member3974252343 : ExtendsTo22 3974252343 :=
  covers_checked (by decide) tree3974252343 (by decide +kernel)

private def tree3974252347 : Cert := (.cap 16278537614420 [[4,10]])
private theorem member3974252347 : ExtendsTo22 3974252347 :=
  covers_checked (by decide) tree3974252347 (by decide +kernel)

private def tree3976651191 : Cert := (.cap 16288363278338 [])
private theorem member3976651191 : ExtendsTo22 3976651191 :=
  covers_checked (by decide) tree3976651191 (by decide +kernel)

private def tree3976685751 : Cert := (.cap 16288504836098 [])
private theorem member3976685751 : ExtendsTo22 3976685751 :=
  covers_checked (by decide) tree3976685751 (by decide +kernel)

private def tree3976685805 : Cert := (.cap 16288505058432 [])
private theorem member3976685805 : ExtendsTo22 3976685805 :=
  covers_checked (by decide) tree3976685805 (by decide +kernel)

private def tree3977683383 : Cert := (.cap 16292591136775 [])
private theorem member3977683383 : ExtendsTo22 3977683383 :=
  covers_checked (by decide) tree3977683383 (by decide +kernel)

private def tree3977699511 : Cert := (.cap 16292657197058 [])
private theorem member3977699511 : ExtendsTo22 3977699511 :=
  covers_checked (by decide) tree3977699511 (by decide +kernel)

private def tree3977937847 : Cert := (.fork 0 (.cap 16293633421334 []) (.fork 1 (.cap 16293633421333 []) (.fork 2 (.cap 16293633421331 []) (.fork 4 (.cap 16293633421319 []) (.hit 16293633421335)))))
private theorem member3977937847 : ExtendsTo22 3977937847 :=
  covers_checked (by decide) tree3977937847 (by decide +kernel)

private def tree3977939827 : Cert := (.fork 2 (.fork 0 (.cap 16293641531538 []) (.fork 1 (.cap 16293641531537 []) (.fork 4 (.cap 16293641531523 []) (.fork 7 (.cap 16293641531411 []) (.hit 16293641531539))))) (.fork 0 (.cap 16293641531414 []) (.fork 1 (.cap 16293641531413 []) (.fork 4 (.cap 16293641531399 []) (.hit 16293641531415)))))
private theorem member3977939827 : ExtendsTo22 3977939827 :=
  covers_checked (by decide) tree3977939827 (by decide +kernel)

private def tree3978003127 : Cert := (.cap 16293900808470 [[4,8]])
private theorem member3978003127 : ExtendsTo22 3978003127 :=
  covers_checked (by decide) tree3978003127 (by decide +kernel)

private def tree3978003175 : Cert := (.cap 16293901004830 [[1,2,3,4]])
private theorem member3978003175 : ExtendsTo22 3978003175 :=
  covers_checked (by decide) tree3978003175 (by decide +kernel)

private def tree3978003310 : Cert := (.cap 16293901557776 [])
private theorem member3978003310 : ExtendsTo22 3978003310 :=
  covers_checked (by decide) tree3978003310 (by decide +kernel)

private def tree3978003382 : Cert := (.cap 16293901852950 [[2,8]])
private theorem member3978003382 : ExtendsTo22 3978003382 :=
  covers_checked (by decide) tree3978003382 (by decide +kernel)

private def tree3978134382 : Cert := (.cap 16294438428706 [])
private theorem member3978134382 : ExtendsTo22 3978134382 :=
  covers_checked (by decide) tree3978134382 (by decide +kernel)

private def tree3978134454 : Cert := (.cap 16294438723598 [])
private theorem member3978134454 : ExtendsTo22 3978134454 :=
  covers_checked (by decide) tree3978134454 (by decide +kernel)

private def tree3978142644 : Cert := (.cap 16294472269830 [])
private theorem member3978142644 : ExtendsTo22 3978142644 :=
  covers_checked (by decide) tree3978142644 (by decide +kernel)

private def tree3980513975 : Cert := (.cap 16304185241866 [])
private theorem member3980513975 : ExtendsTo22 3980513975 :=
  covers_checked (by decide) tree3980513975 (by decide +kernel)

private def tree3980515511 : Cert := (.cap 16304191533448 [])
private theorem member3980515511 : ExtendsTo22 3980515511 :=
  covers_checked (by decide) tree3980515511 (by decide +kernel)

private def tree3980515895 : Cert := (.cap 16304193106184 [])
private theorem member3980515895 : ExtendsTo22 3980515895 :=
  covers_checked (by decide) tree3980515895 (by decide +kernel)

private def tree3980515899 : Cert := (.cap 16304193123728 [[4,8]])
private theorem member3980515899 : ExtendsTo22 3980515899 :=
  covers_checked (by decide) tree3980515899 (by decide +kernel)

theorem expand003 : Every ExtendsTo22 suffix003 := by
  intro w listed
  simp only [suffix003,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact member3965388654
  · exact member3965420215
  · exact member3965420263
  · exact member3965421262
  · exact member3974252343
  · exact member3974252347
  · exact member3976651191
  · exact member3976685751
  · exact member3976685805
  · exact member3977683383
  · exact member3977699511
  · exact member3977937847
  · exact member3977939827
  · exact member3978003127
  · exact member3978003175
  · exact member3978003310
  · exact member3978003382
  · exact member3978134382
  · exact member3978134454
  · exact member3978142644
  · exact member3980513975
  · exact member3980515511
  · exact member3980515895
  · exact member3980515899

#print axioms expand003
end Erdos142Interval90.SparseMidpoint.FourSites
