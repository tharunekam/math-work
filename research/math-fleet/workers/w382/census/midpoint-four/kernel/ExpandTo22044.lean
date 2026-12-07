import FourRankBase

namespace Erdos142Interval90.SparseMidpoint.FourSites
open Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree7977791706 : Cert := (.cap 32677034834176 [])
private theorem member7977791706 : ExtendsTo22 7977791706 :=
  covers_checked (by decide) tree7977791706 (by decide +kernel)

private def tree7977807927 : Cert := (.cap 32677101269792 [])
private theorem member7977807927 : ExtendsTo22 7977807927 :=
  covers_checked (by decide) tree7977807927 (by decide +kernel)

private def tree7977807931 : Cert := (.cap 32677101287168 [])
private theorem member7977807931 : ExtendsTo22 7977807931 :=
  covers_checked (by decide) tree7977807931 (by decide +kernel)

private def tree7977807963 : Cert := (.cap 32677101419776 [])
private theorem member7977807963 : ExtendsTo22 7977807963 :=
  covers_checked (by decide) tree7977807963 (by decide +kernel)

private def tree7977807975 : Cert := (.cap 32677101466928 [[8,10]])
private theorem member7977807975 : ExtendsTo22 7977807975 :=
  covers_checked (by decide) tree7977807975 (by decide +kernel)

private def tree7977807979 : Cert := (.cap 32677101483280 [])
private theorem member7977807979 : ExtendsTo22 7977807979 :=
  covers_checked (by decide) tree7977807979 (by decide +kernel)

private def tree7977807981 : Cert := (.cap 32677101493524 [[8,10],[4,11]])
private theorem member7977807981 : ExtendsTo22 7977807981 :=
  covers_checked (by decide) tree7977807981 (by decide +kernel)

private def tree7977807982 : Cert := (.cap 32677101495568 [])
private theorem member7977807982 : ExtendsTo22 7977807982 :=
  covers_checked (by decide) tree7977807982 (by decide +kernel)

private def tree7977807987 : Cert := (.cap 32677101518112 [[10,11]])
private theorem member7977807987 : ExtendsTo22 7977807987 :=
  covers_checked (by decide) tree7977807987 (by decide +kernel)

private def tree7977807990 : Cert := (.cap 32677101530400 [[8,11]])
private theorem member7977807990 : ExtendsTo22 7977807990 :=
  covers_checked (by decide) tree7977807990 (by decide +kernel)

private def tree7977863022 : Cert := (.cap 32677326938405 [[2,8]])
private theorem member7977863022 : ExtendsTo22 7977863022 :=
  covers_checked (by decide) tree7977863022 (by decide +kernel)

private def tree7977976283 : Cert := (.cap 32677790857216 [])
private theorem member7977976283 : ExtendsTo22 7977976283 :=
  covers_checked (by decide) tree7977976283 (by decide +kernel)

private def tree7978008923 : Cert := (.cap 32677924550688 [])
private theorem member7978008923 : ExtendsTo22 7978008923 :=
  covers_checked (by decide) tree7978008923 (by decide +kernel)

private def tree7978041563 : Cert := (.cap 32678058244352 [])
private theorem member7978041563 : ExtendsTo22 7978041563 :=
  covers_checked (by decide) tree7978041563 (by decide +kernel)

theorem expand044 : Every ExtendsTo22 suffix044 := by
  intro w listed
  simp only [suffix044,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact member7977791706
  · exact member7977807927
  · exact member7977807931
  · exact member7977807963
  · exact member7977807975
  · exact member7977807979
  · exact member7977807981
  · exact member7977807982
  · exact member7977807987
  · exact member7977807990
  · exact member7977863022
  · exact member7977976283
  · exact member7978008923
  · exact member7978041563

#print axioms expand044
end Erdos142Interval90.SparseMidpoint.FourSites
