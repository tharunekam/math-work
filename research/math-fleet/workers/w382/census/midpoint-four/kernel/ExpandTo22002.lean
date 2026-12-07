import FourRankBase

namespace Erdos142Interval90.SparseMidpoint.FourSites
open Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree3696984807 : Cert := (.cap 15142849769500 [])
private theorem member3696984807 : ExtendsTo22 3696984807 :=
  covers_checked (by decide) tree3696984807 (by decide +kernel)

private def tree3696984989 : Cert := (.cap 15142850515012 [])
private theorem member3696984989 : ExtendsTo22 3696984989 :=
  covers_checked (by decide) tree3696984989 (by decide +kernel)

private def tree3696985013 : Cert := (.cap 15142850613252 [])
private theorem member3696985013 : ExtendsTo22 3696985013 :=
  covers_checked (by decide) tree3696985013 (by decide +kernel)

private def tree3696986679 : Cert := (.cap 15142857437444 [])
private theorem member3696986679 : ExtendsTo22 3696986679 :=
  covers_checked (by decide) tree3696986679 (by decide +kernel)

private def tree3696986993 : Cert := (.cap 15142858723333 [])
private theorem member3696986993 : ExtendsTo22 3696986993 :=
  covers_checked (by decide) tree3696986993 (by decide +kernel)

private def tree3705810381 : Cert := (.fork 0 (.fork 2 (.cap 15178999320664 []) (.fork 3 (.cap 15178999320660 []) (.fork 4 (.cap 15178999320652 []) (.fork 6 (.cap 15178999320604 []) (.hit 15178999320668))))) (.fork 2 (.cap 15178999320601 []) (.fork 3 (.cap 15178999320597 []) (.fork 4 (.cap 15178999320589 []) (.hit 15178999320605)))))
private theorem member3705810381 : ExtendsTo22 3705810381 :=
  covers_checked (by decide) tree3705810381 (by decide +kernel)

private def tree3705816887 : Cert := (.cap 15179025969234 [])
private theorem member3705816887 : ExtendsTo22 3705816887 :=
  covers_checked (by decide) tree3705816887 (by decide +kernel)

private def tree3705816891 : Cert := (.cap 15179025986644 [[4,10]])
private theorem member3705816891 : ExtendsTo22 3705816891 :=
  covers_checked (by decide) tree3705816891 (by decide +kernel)

private def tree3806092171 : Cert := (.cap 15589753532481 [])
private theorem member3806092171 : ExtendsTo22 3806092171 :=
  covers_checked (by decide) tree3806092171 (by decide +kernel)

private def tree3871585390 : Cert := (.cap 15858013758024 [])
private theorem member3871585390 : ExtendsTo22 3871585390 :=
  covers_checked (by decide) tree3871585390 (by decide +kernel)

private def tree3875987895 : Cert := (.cap 15876046418433 [])
private theorem member3875987895 : ExtendsTo22 3875987895 :=
  covers_checked (by decide) tree3875987895 (by decide +kernel)

private def tree3876022509 : Cert := (.cap 15876188196992 [])
private theorem member3876022509 : ExtendsTo22 3876022509 :=
  covers_checked (by decide) tree3876022509 (by decide +kernel)

private def tree3879850679 : Cert := (.cap 15891868381450 [])
private theorem member3879850679 : ExtendsTo22 3879850679 :=
  covers_checked (by decide) tree3879850679 (by decide +kernel)

private def tree3879852215 : Cert := (.cap 15891874672904 [])
private theorem member3879852215 : ExtendsTo22 3879852215 :=
  covers_checked (by decide) tree3879852215 (by decide +kernel)

private def tree3879852599 : Cert := (.cap 15891876245768 [])
private theorem member3879852599 : ExtendsTo22 3879852599 :=
  covers_checked (by decide) tree3879852599 (by decide +kernel)

private def tree3879852603 : Cert := (.cap 15891876263176 [])
private theorem member3879852603 : ExtendsTo22 3879852603 :=
  covers_checked (by decide) tree3879852603 (by decide +kernel)

private def tree3879852695 : Cert := (.cap 15891876638984 [])
private theorem member3879852695 : ExtendsTo22 3879852695 :=
  covers_checked (by decide) tree3879852695 (by decide +kernel)

private def tree3915088567 : Cert := (.cap 16036202770710 [[4,8]])
private theorem member3915088567 : ExtendsTo22 3915088567 :=
  covers_checked (by decide) tree3915088567 (by decide +kernel)

private def tree3915088615 : Cert := (.fork 3 (.fork 1 (.cap 16036202967316 []) (.fork 2 (.cap 16036202967314 []) (.fork 4 (.cap 16036202967302 []) (.fork 8 (.cap 16036202967062 []) (.hit 16036202967318))))) (.cap 16036202967070 [[1,2,4]]))
private theorem member3915088615 : ExtendsTo22 3915088615 :=
  covers_checked (by decide) tree3915088615 (by decide +kernel)

private def tree3922778683 : Cert := (.cap 16067701485744 [])
private theorem member3922778683 : ExtendsTo22 3922778683 :=
  covers_checked (by decide) tree3922778683 (by decide +kernel)

private def tree3961226167 : Cert := (.cap 16225182380038 [])
private theorem member3961226167 : ExtendsTo22 3961226167 :=
  covers_checked (by decide) tree3961226167 (by decide +kernel)

private def tree3964785335 : Cert := (.cap 16239760732170 [])
private theorem member3964785335 : ExtendsTo22 3964785335 :=
  covers_checked (by decide) tree3964785335 (by decide +kernel)

private def tree3964787259 : Cert := (.cap 16239768613008 [])
private theorem member3964787259 : ExtendsTo22 3964787259 :=
  covers_checked (by decide) tree3964787259 (by decide +kernel)

private def tree3965387703 : Cert := (.cap 16242228031494 [])
private theorem member3965387703 : ExtendsTo22 3965387703 :=
  covers_checked (by decide) tree3965387703 (by decide +kernel)

theorem expand002 : Every ExtendsTo22 suffix002 := by
  intro w listed
  simp only [suffix002,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact member3696984807
  · exact member3696984989
  · exact member3696985013
  · exact member3696986679
  · exact member3696986993
  · exact member3705810381
  · exact member3705816887
  · exact member3705816891
  · exact member3806092171
  · exact member3871585390
  · exact member3875987895
  · exact member3876022509
  · exact member3879850679
  · exact member3879852215
  · exact member3879852599
  · exact member3879852603
  · exact member3879852695
  · exact member3915088567
  · exact member3915088615
  · exact member3922778683
  · exact member3961226167
  · exact member3964785335
  · exact member3964787259
  · exact member3965387703

#print axioms expand002
end Erdos142Interval90.SparseMidpoint.FourSites
