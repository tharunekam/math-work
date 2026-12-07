import FourRankBase

namespace Erdos142Interval90.SparseMidpoint.FourSites
open Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree3980515991 : Cert := (.cap 16304193499400 [])
private theorem member3980515991 : ExtendsTo22 3980515991 :=
  covers_checked (by decide) tree3980515991 (by decide +kernel)

private def tree3981148855 : Cert := (.cap 16306785710358 [[4,8]])
private theorem member3981148855 : ExtendsTo22 3981148855 :=
  covers_checked (by decide) tree3981148855 (by decide +kernel)

private def tree3981148903 : Cert := (.fork 1 (.fork 2 (.cap 16306785907736 []) (.fork 3 (.cap 16306785907732 []) (.fork 4 (.cap 16306785907724 []) (.fork 10 (.cap 16306785906716 []) (.hit 16306785907740))))) (.cap 16306785906718 [[2,3,4]]))
private theorem member3981148903 : ExtendsTo22 3981148903 :=
  covers_checked (by decide) tree3981148903 (by decide +kernel)

private def tree3981150775 : Cert := (.cap 16306793574676 [])
private theorem member3981150775 : ExtendsTo22 3981150775 :=
  covers_checked (by decide) tree3981150775 (by decide +kernel)

private def tree3984814299 : Cert := (.cap 16321799370768 [])
private theorem member3984814299 : ExtendsTo22 3984814299 :=
  covers_checked (by decide) tree3984814299 (by decide +kernel)

private def tree3984814446 : Cert := (.cap 16321799971472 [])
private theorem member3984814446 : ExtendsTo22 3984814446 :=
  covers_checked (by decide) tree3984814446 (by decide +kernel)

private def tree3984830830 : Cert := (.cap 16321867079824 [])
private theorem member3984830830 : ExtendsTo22 3984830830 :=
  covers_checked (by decide) tree3984830830 (by decide +kernel)

private def tree3984943287 : Cert := (.cap 16322327703554 [])
private theorem member3984943287 : ExtendsTo22 3984943287 :=
  covers_checked (by decide) tree3984943287 (by decide +kernel)

private def tree3984943341 : Cert := (.cap 16322327925890 [])
private theorem member3984943341 : ExtendsTo22 3984943341 :=
  covers_checked (by decide) tree3984943341 (by decide +kernel)

private def tree3984944187 : Cert := (.cap 16322331389962 [])
private theorem member3984944187 : ExtendsTo22 3984944187 :=
  covers_checked (by decide) tree3984944187 (by decide +kernel)

private def tree3985032046 : Cert := (.cap 16322691261568 [])
private theorem member3985032046 : ExtendsTo22 3985032046 :=
  covers_checked (by decide) tree3985032046 (by decide +kernel)

private def tree3985072311 : Cert := (.cap 16322856185858 [])
private theorem member3985072311 : ExtendsTo22 3985072311 :=
  covers_checked (by decide) tree3985072311 (by decide +kernel)

private def tree3985072347 : Cert := (.cap 16322856335376 [])
private theorem member3985072347 : ExtendsTo22 3985072347 :=
  covers_checked (by decide) tree3985072347 (by decide +kernel)

private def tree3985072359 : Cert := (.cap 16322856383490 [])
private theorem member3985072359 : ExtendsTo22 3985072359 :=
  covers_checked (by decide) tree3985072359 (by decide +kernel)

private def tree3985072365 : Cert := (.cap 16322856410240 [])
private theorem member3985072365 : ExtendsTo22 3985072365 :=
  covers_checked (by decide) tree3985072365 (by decide +kernel)

private def tree3988838967 : Cert := (.cap 16338284408968 [])
private theorem member3988838967 : ExtendsTo22 3988838967 :=
  covers_checked (by decide) tree3988838967 (by decide +kernel)

private def tree3988838971 : Cert := (.cap 16338284426384 [])
private theorem member3988838971 : ExtendsTo22 3988838971 :=
  covers_checked (by decide) tree3988838971 (by decide +kernel)

private def tree3988856045 : Cert := (.cap 16338354360360 [])
private theorem member3988856045 : ExtendsTo22 3988856045 :=
  covers_checked (by decide) tree3988856045 (by decide +kernel)

private def tree3988863213 : Cert := (.cap 16338383721600 [])
private theorem member3988863213 : ExtendsTo22 3988863213 :=
  covers_checked (by decide) tree3988863213 (by decide +kernel)

private def tree3988871351 : Cert := (.cap 16338417053832 [])
private theorem member3988871351 : ExtendsTo22 3988871351 :=
  covers_checked (by decide) tree3988871351 (by decide +kernel)

private def tree3988894830 : Cert := (.cap 16338513223810 [])
private theorem member3988894830 : ExtendsTo22 3988894830 :=
  covers_checked (by decide) tree3988894830 (by decide +kernel)

private def tree3988895853 : Cert := (.cap 16338517417088 [])
private theorem member3988895853 : ExtendsTo22 3988895853 :=
  covers_checked (by decide) tree3988895853 (by decide +kernel)

private def tree3988903991 : Cert := (.cap 16338550747784 [])
private theorem member3988903991 : ExtendsTo22 3988903991 :=
  covers_checked (by decide) tree3988903991 (by decide +kernel)

private def tree3988903995 : Cert := (.cap 16338550765200 [[7,10]])
private theorem member3988903995 : ExtendsTo22 3988903995 :=
  covers_checked (by decide) tree3988903995 (by decide +kernel)

theorem expand004 : Every ExtendsTo22 suffix004 := by
  intro w listed
  simp only [suffix004,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact member3980515991
  · exact member3981148855
  · exact member3981148903
  · exact member3981150775
  · exact member3984814299
  · exact member3984814446
  · exact member3984830830
  · exact member3984943287
  · exact member3984943341
  · exact member3984944187
  · exact member3985032046
  · exact member3985072311
  · exact member3985072347
  · exact member3985072359
  · exact member3985072365
  · exact member3988838967
  · exact member3988838971
  · exact member3988856045
  · exact member3988863213
  · exact member3988871351
  · exact member3988894830
  · exact member3988895853
  · exact member3988903991
  · exact member3988903995

#print axioms expand004
end Erdos142Interval90.SparseMidpoint.FourSites
