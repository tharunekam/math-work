import FourRankBase

namespace Erdos142Interval90.SparseMidpoint.FourSites
open Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree7961010651 : Cert := (.cap 32608299628612 [])
private theorem member7961010651 : ExtendsTo22 7961010651 :=
  covers_checked (by decide) tree7961010651 (by decide +kernel)

private def tree7961014491 : Cert := (.cap 32677034834176 [])
private theorem member7961014491 : ExtendsTo22 7961014491 :=
  covers_checked (by decide) tree7961014491 (by decide +kernel)

private def tree7961014731 : Cert := (.cap 32608316340488 [])
private theorem member7961014731 : ExtendsTo22 7961014731 :=
  covers_checked (by decide) tree7961014731 (by decide +kernel)

private def tree7961027950 : Cert := (.cap 32608370483732 [])
private theorem member7961027950 : ExtendsTo22 7961027950 :=
  covers_checked (by decide) tree7961027950 (by decide +kernel)

private def tree7961031015 : Cert := (.cap 32608383039272 [[3,8],[5,9]])
private theorem member7961031015 : ExtendsTo22 7961031015 :=
  covers_checked (by decide) tree7961031015 (by decide +kernel)

private def tree7961031019 : Cert := (.cap 32608383054081 [])
private theorem member7961031019 : ExtendsTo22 7961031019 :=
  covers_checked (by decide) tree7961031019 (by decide +kernel)

private def tree7961031021 : Cert := (.cap 32608383062276 [])
private theorem member7961031021 : ExtendsTo22 7961031021 :=
  covers_checked (by decide) tree7961031021 (by decide +kernel)

private def tree7961031022 : Cert := (.cap 32608383066896 [])
private theorem member7961031022 : ExtendsTo22 7961031022 :=
  covers_checked (by decide) tree7961031022 (by decide +kernel)

private def tree7961031771 : Cert := (.cap 32608386136065 [])
private theorem member7961031771 : ExtendsTo22 7961031771 :=
  covers_checked (by decide) tree7961031771 (by decide +kernel)

private def tree7961031790 : Cert := (.cap 32608386212368 [])
private theorem member7961031790 : ExtendsTo22 7961031790 :=
  covers_checked (by decide) tree7961031790 (by decide +kernel)

private def tree7961031798 : Cert := (.cap 32608386247456 [[5,9]])
private theorem member7961031798 : ExtendsTo22 7961031798 :=
  covers_checked (by decide) tree7961031798 (by decide +kernel)

private def tree7961031982 : Cert := (.cap 32608386998800 [])
private theorem member7961031982 : ExtendsTo22 7961031982 :=
  covers_checked (by decide) tree7961031982 (by decide +kernel)

private def tree7961264603 : Cert := (.cap 32609339815936 [])
private theorem member7961264603 : ExtendsTo22 7961264603 :=
  covers_checked (by decide) tree7961264603 (by decide +kernel)

private def tree7961265565 : Cert := (.cap 32609343756416 [])
private theorem member7961265565 : ExtendsTo22 7961265565 :=
  covers_checked (by decide) tree7961265565 (by decide +kernel)

private def tree7961930139 : Cert := (.cap 32612065849932 [[2,9]])
private theorem member7961930139 : ExtendsTo22 7961930139 :=
  covers_checked (by decide) tree7961930139 (by decide +kernel)

private def tree7962042807 : Cert := (.cap 32612527337508 [])
private theorem member7962042807 : ExtendsTo22 7962042807 :=
  covers_checked (by decide) tree7962042807 (by decide +kernel)

private def tree7962044823 : Cert := (.cap 32612535595076 [])
private theorem member7962044823 : ExtendsTo22 7962044823 :=
  covers_checked (by decide) tree7962044823 (by decide +kernel)

private def tree7962044827 : Cert := (.cap 32612535611461 [])
private theorem member7962044827 : ExtendsTo22 7962044827 :=
  covers_checked (by decide) tree7962044827 (by decide +kernel)

private def tree7962044829 : Cert := (.cap 32612535619780 [])
private theorem member7962044829 : ExtendsTo22 7962044829 :=
  covers_checked (by decide) tree7962044829 (by decide +kernel)

private def tree7962296759 : Cert := (.cap 32613567525026 [])
private theorem member7962296759 : ExtendsTo22 7962296759 :=
  covers_checked (by decide) tree7962296759 (by decide +kernel)

private def tree7962296795 : Cert := (.cap 32613567674401 [])
private theorem member7962296795 : ExtendsTo22 7962296795 :=
  covers_checked (by decide) tree7962296795 (by decide +kernel)

private def tree7962297710 : Cert := (.cap 32613571420716 [[5,9]])
private theorem member7962297710 : ExtendsTo22 7962297710 :=
  covers_checked (by decide) tree7962297710 (by decide +kernel)

private def tree7962297806 : Cert := (.fork 2 (.fork 3 (.cap 32613571815472 []) (.fork 4 (.cap 32613571815464 []) (.fork 5 (.cap 32613571815448 []) (.fork 11 (.cap 32613571813432 []) (.hit 32613571815480))))) (.cap 32613571813436 [[3,4,5]]))
private theorem member7962297806 : ExtendsTo22 7962297806 :=
  covers_checked (by decide) tree7962297806 (by decide +kernel)

private def tree7962301550 : Cert := (.cap 32613587149352 [])
private theorem member7962301550 : ExtendsTo22 7962301550 :=
  covers_checked (by decide) tree7962301550 (by decide +kernel)

theorem expand036 : Every ExtendsTo22 suffix036 := by
  intro w listed
  simp only [suffix036,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact member7961010651
  · exact member7961014491
  · exact member7961014731
  · exact member7961027950
  · exact member7961031015
  · exact member7961031019
  · exact member7961031021
  · exact member7961031022
  · exact member7961031771
  · exact member7961031790
  · exact member7961031798
  · exact member7961031982
  · exact member7961264603
  · exact member7961265565
  · exact member7961930139
  · exact member7962042807
  · exact member7962044823
  · exact member7962044827
  · exact member7962044829
  · exact member7962296759
  · exact member7962296795
  · exact member7962297710
  · exact member7962297806
  · exact member7962301550

#print axioms expand036
end Erdos142Interval90.SparseMidpoint.FourSites
