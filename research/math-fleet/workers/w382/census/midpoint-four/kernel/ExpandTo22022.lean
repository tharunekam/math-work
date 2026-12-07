import FourRankBase

namespace Erdos142Interval90.SparseMidpoint.FourSites
open Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree7365648807 : Cert := (.cap 30169697579521 [])
private theorem member7365648807 : ExtendsTo22 7365648807 :=
  covers_checked (by decide) tree7365648807 (by decide +kernel)

private def tree7365648819 : Cert := (.cap 30169697579529 [[3,14]])
private theorem member7365648819 : ExtendsTo22 7365648819 :=
  covers_checked (by decide) tree7365648819 (by decide +kernel)

private def tree7365648821 : Cert := (.cap 30169697579521 [])
private theorem member7365648821 : ExtendsTo22 7365648821 :=
  covers_checked (by decide) tree7365648821 (by decide +kernel)

private def tree7365648822 : Cert := (.cap 30169697579521 [])
private theorem member7365648822 : ExtendsTo22 7365648822 :=
  covers_checked (by decide) tree7365648822 (by decide +kernel)

private def tree7365648839 : Cert := (.cap 30169697644561 [])
private theorem member7365648839 : ExtendsTo22 7365648839 :=
  covers_checked (by decide) tree7365648839 (by decide +kernel)

private def tree7365648851 : Cert := (.cap 30169697693721 [])
private theorem member7365648851 : ExtendsTo22 7365648851 :=
  covers_checked (by decide) tree7365648851 (by decide +kernel)

private def tree7365649053 : Cert := (.cap 30169698521217 [])
private theorem member7365649053 : ExtendsTo22 7365649053 :=
  covers_checked (by decide) tree7365649053 (by decide +kernel)

private def tree7365649116 : Cert := (.cap 30169698780161 [])
private theorem member7365649116 : ExtendsTo22 7365649116 :=
  covers_checked (by decide) tree7365649116 (by decide +kernel)

private def tree7365649301 : Cert := (.cap 30169699537553 [[0,7]])
private theorem member7365649301 : ExtendsTo22 7365649301 :=
  covers_checked (by decide) tree7365649301 (by decide +kernel)

private def tree7365681335 : Cert := (.cap 30169830748673 [])
private theorem member7365681335 : ExtendsTo22 7365681335 :=
  covers_checked (by decide) tree7365681335 (by decide +kernel)

private def tree7365681371 : Cert := (.cap 30169830897673 [])
private theorem member7365681371 : ExtendsTo22 7365681371 :=
  covers_checked (by decide) tree7365681371 (by decide +kernel)

private def tree7365681383 : Cert := (.cap 30169830945345 [])
private theorem member7365681383 : ExtendsTo22 7365681383 :=
  covers_checked (by decide) tree7365681383 (by decide +kernel)

private def tree7365681389 : Cert := (.cap 30169830971457 [])
private theorem member7365681389 : ExtendsTo22 7365681389 :=
  covers_checked (by decide) tree7365681389 (by decide +kernel)

private def tree7365681821 : Cert := (.cap 30169832739329 [])
private theorem member7365681821 : ExtendsTo22 7365681821 :=
  covers_checked (by decide) tree7365681821 (by decide +kernel)

private def tree7365681884 : Cert := (.cap 30169832997409 [])
private theorem member7365681884 : ExtendsTo22 7365681884 :=
  covers_checked (by decide) tree7365681884 (by decide +kernel)

private def tree7365826205 : Cert := (.cap 30170424136008 [])
private theorem member7365826205 : ExtendsTo22 7365826205 :=
  covers_checked (by decide) tree7365826205 (by decide +kernel)

private def tree7365955803 : Cert := (.cap 30170954971144 [])
private theorem member7365955803 : ExtendsTo22 7365955803 :=
  covers_checked (by decide) tree7365955803 (by decide +kernel)

private def tree7365958173 : Cert := (.cap 30170964676936 [])
private theorem member7365958173 : ExtendsTo22 7365958173 :=
  covers_checked (by decide) tree7365958173 (by decide +kernel)

private def tree7366017975 : Cert := (.cap 30171209625601 [])
private theorem member7366017975 : ExtendsTo22 7366017975 :=
  covers_checked (by decide) tree7366017975 (by decide +kernel)

private def tree7366083255 : Cert := (.cap 30171477012545 [])
private theorem member7366083255 : ExtendsTo22 7366083255 :=
  covers_checked (by decide) tree7366083255 (by decide +kernel)

private def tree7366083303 : Cert := (.cap 30171477209157 [])
private theorem member7366083303 : ExtendsTo22 7366083303 :=
  covers_checked (by decide) tree7366083303 (by decide +kernel)

private def tree7366148535 : Cert := (.cap 30171744399881 [])
private theorem member7366148535 : ExtendsTo22 7366148535 :=
  covers_checked (by decide) tree7366148535 (by decide +kernel)

private def tree7366148571 : Cert := (.cap 30171744546841 [])
private theorem member7366148571 : ExtendsTo22 7366148571 :=
  covers_checked (by decide) tree7366148571 (by decide +kernel)

private def tree7366149021 : Cert := (.cap 30171746390097 [])
private theorem member7366149021 : ExtendsTo22 7366149021 :=
  covers_checked (by decide) tree7366149021 (by decide +kernel)

theorem expand022 : Every ExtendsTo22 suffix022 := by
  intro w listed
  simp only [suffix022,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact member7365648807
  · exact member7365648819
  · exact member7365648821
  · exact member7365648822
  · exact member7365648839
  · exact member7365648851
  · exact member7365649053
  · exact member7365649116
  · exact member7365649301
  · exact member7365681335
  · exact member7365681371
  · exact member7365681383
  · exact member7365681389
  · exact member7365681821
  · exact member7365681884
  · exact member7365826205
  · exact member7365955803
  · exact member7365958173
  · exact member7366017975
  · exact member7366083255
  · exact member7366083303
  · exact member7366148535
  · exact member7366148571
  · exact member7366149021

#print axioms expand022
end Erdos142Interval90.SparseMidpoint.FourSites
