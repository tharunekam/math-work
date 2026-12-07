import FourRankBase

namespace Erdos142Interval90.SparseMidpoint.FourSites
open Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree6198004539 : Cert := (.cap 25387026591825 [])
private theorem member6198004539 : ExtendsTo22 6198004539 :=
  covers_checked (by decide) tree6198004539 (by decide +kernel)

private def tree6198004595 : Cert := (.cap 25387026821137 [])
private theorem member6198004595 : ExtendsTo22 6198004595 :=
  covers_checked (by decide) tree6198004595 (by decide +kernel)

private def tree6198004631 : Cert := (.cap 25387026968785 [[0,7]])
private theorem member6198004631 : ExtendsTo22 6198004631 :=
  covers_checked (by decide) tree6198004631 (by decide +kernel)

private def tree6198004635 : Cert := (.cap 25387026985041 [])
private theorem member6198004635 : ExtendsTo22 6198004635 :=
  covers_checked (by decide) tree6198004635 (by decide +kernel)

private def tree6198004637 : Cert := (.fork 0 (.cap 25387026993264 []) (.fork 4 (.cap 25387026993249 []) (.fork 5 (.cap 25387026993233 []) (.fork 6 (.cap 25387026993201 []) (.hit 25387026993265)))))
private theorem member6198004637 : ExtendsTo22 6198004637 :=
  covers_checked (by decide) tree6198004637 (by decide +kernel)

private def tree6198013381 : Cert := (.cap 25387062808597 [])
private theorem member6198013381 : ExtendsTo22 6198013381 :=
  covers_checked (by decide) tree6198013381 (by decide +kernel)

private def tree6200132535 : Cert := (.cap 25395742863505 [])
private theorem member6200132535 : ExtendsTo22 6200132535 :=
  covers_checked (by decide) tree6200132535 (by decide +kernel)

private def tree6204294071 : Cert := (.fork 7 (.fork 0 (.cap 25412788514898 []) (.fork 1 (.cap 25412788514897 []) (.fork 4 (.cap 25412788514883 []) (.fork 6 (.cap 25412788514835 []) (.hit 25412788514899))))) (.cap 25412788515024 []))
private theorem member6204294071 : ExtendsTo22 6204294071 :=
  covers_checked (by decide) tree6204294071 (by decide +kernel)

private def tree6204326583 : Cert := (.cap 25412921684177 [[0,7]])
private theorem member6204326583 : ExtendsTo22 6204326583 :=
  covers_checked (by decide) tree6204326583 (by decide +kernel)

private def tree6204326631 : Cert := (.fork 0 (.cap 25412921881620 []) (.fork 2 (.cap 25412921881617 []) (.fork 4 (.cap 25412921881605 []) (.fork 10 (.cap 25412921880597 []) (.hit 25412921881621)))))
private theorem member6204326631 : ExtendsTo22 6204326631 :=
  covers_checked (by decide) tree6204326631 (by decide +kernel)

private def tree6210552759 : Cert := (.cap 25438424100896 [])
private theorem member6210552759 : ExtendsTo22 6210552759 :=
  covers_checked (by decide) tree6210552759 (by decide +kernel)

private def tree6210569063 : Cert := (.cap 25438490882052 [])
private theorem member6210569063 : ExtendsTo22 6210569063 :=
  covers_checked (by decide) tree6210569063 (by decide +kernel)

private def tree6212247991 : Cert := (.cap 25445367771712 [])
private theorem member6212247991 : ExtendsTo22 6212247991 :=
  covers_checked (by decide) tree6212247991 (by decide +kernel)

private def tree6215002907 : Cert := (.cap 25456651907681 [[6,9]])
private theorem member6215002907 : ExtendsTo22 6215002907 :=
  covers_checked (by decide) tree6215002907 (by decide +kernel)

private def tree6216860123 : Cert := (.cap 25464259063947 [[1,7]])
private theorem member6216860123 : ExtendsTo22 6216860123 :=
  covers_checked (by decide) tree6216860123 (by decide +kernel)

private def tree6216861085 : Cert := (.cap 25464263004296 [])
private theorem member6216861085 : ExtendsTo22 6216861085 :=
  covers_checked (by decide) tree6216861085 (by decide +kernel)

private def tree6216925659 : Cert := (.cap 25464527499267 [])
private theorem member6216925659 : ExtendsTo22 6216925659 :=
  covers_checked (by decide) tree6216925659 (by decide +kernel)

private def tree6216926621 : Cert := (.cap 25464531439745 [])
private theorem member6216926621 : ExtendsTo22 6216926621 :=
  covers_checked (by decide) tree6216926621 (by decide +kernel)

private def tree6216929754 : Cert := (.cap 25464544272387 [])
private theorem member6216929754 : ExtendsTo22 6216929754 :=
  covers_checked (by decide) tree6216929754 (by decide +kernel)

private def tree6221293979 : Cert := (.cap 25482420138569 [[6,9]])
private theorem member6221293979 : ExtendsTo22 6221293979 :=
  covers_checked (by decide) tree6221293979 (by decide +kernel)

private def tree6221406647 : Cert := (.cap 25482881626692 [])
private theorem member6221406647 : ExtendsTo22 6221406647 :=
  covers_checked (by decide) tree6221406647 (by decide +kernel)

private def tree6221406683 : Cert := (.cap 25482881773633 [])
private theorem member6221406683 : ExtendsTo22 6221406683 :=
  covers_checked (by decide) tree6221406683 (by decide +kernel)

private def tree6224798135 : Cert := (.cap 25496773161489 [])
private theorem member6224798135 : ExtendsTo22 6224798135 :=
  covers_checked (by decide) tree6224798135 (by decide +kernel)

private def tree6226565687 : Cert := (.cap 25504013054244 [])
private theorem member6226565687 : ExtendsTo22 6226565687 :=
  covers_checked (by decide) tree6226565687 (by decide +kernel)

theorem expand010 : Every ExtendsTo22 suffix010 := by
  intro w listed
  simp only [suffix010,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact member6198004539
  · exact member6198004595
  · exact member6198004631
  · exact member6198004635
  · exact member6198004637
  · exact member6198013381
  · exact member6200132535
  · exact member6204294071
  · exact member6204326583
  · exact member6204326631
  · exact member6210552759
  · exact member6210569063
  · exact member6212247991
  · exact member6215002907
  · exact member6216860123
  · exact member6216861085
  · exact member6216925659
  · exact member6216926621
  · exact member6216929754
  · exact member6221293979
  · exact member6221406647
  · exact member6221406683
  · exact member6224798135
  · exact member6226565687

#print axioms expand010
end Erdos142Interval90.SparseMidpoint.FourSites
