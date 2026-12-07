import FourRankBase

namespace Erdos142Interval90.SparseMidpoint.FourSites
open Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree7365421293 : Cert := (.cap 30168765616193 [])
private theorem member7365421293 : ExtendsTo22 7365421293 :=
  covers_checked (by decide) tree7365421293 (by decide +kernel)

private def tree7365423323 : Cert := (.cap 30168773933064 [])
private theorem member7365423323 : ExtendsTo22 7365423323 :=
  covers_checked (by decide) tree7365423323 (by decide +kernel)

private def tree7365439707 : Cert := (.cap 30168841041928 [])
private theorem member7365439707 : ExtendsTo22 7365439707 :=
  covers_checked (by decide) tree7365439707 (by decide +kernel)

private def tree7365510071 : Cert := (.cap 30169129250817 [])
private theorem member7365510071 : ExtendsTo22 7365510071 :=
  covers_checked (by decide) tree7365510071 (by decide +kernel)

private def tree7365517751 : Cert := (.cap 30169697579521 [])
private theorem member7365517751 : ExtendsTo22 7365517751 :=
  covers_checked (by decide) tree7365517751 (by decide +kernel)

private def tree7365518231 : Cert := (.cap 30169162674705 [])
private theorem member7365518231 : ExtendsTo22 7365518231 :=
  covers_checked (by decide) tree7365518231 (by decide +kernel)

private def tree7365518261 : Cert := (.cap 30169162797569 [])
private theorem member7365518261 : ExtendsTo22 7365518261 :=
  covers_checked (by decide) tree7365518261 (by decide +kernel)

private def tree7365570743 : Cert := (.cap 30169377763392 [])
private theorem member7365570743 : ExtendsTo22 7365570743 :=
  covers_checked (by decide) tree7365570743 (by decide +kernel)

private def tree7365575351 : Cert := (.cap 30169396637697 [])
private theorem member7365575351 : ExtendsTo22 7365575351 :=
  covers_checked (by decide) tree7365575351 (by decide +kernel)

private def tree7365575399 : Cert := (.cap 30169396834369 [])
private theorem member7365575399 : ExtendsTo22 7365575399 :=
  covers_checked (by decide) tree7365575399 (by decide +kernel)

private def tree7365616055 : Cert := (.cap 30169697579521 [])
private theorem member7365616055 : ExtendsTo22 7365616055 :=
  covers_checked (by decide) tree7365616055 (by decide +kernel)

private def tree7365632439 : Cert := (.cap 30169697579521 [])
private theorem member7365632439 : ExtendsTo22 7365632439 :=
  covers_checked (by decide) tree7365632439 (by decide +kernel)

private def tree7365640631 : Cert := (.cap 30169697579529 [[3,25]])
private theorem member7365640631 : ExtendsTo22 7365640631 :=
  covers_checked (by decide) tree7365640631 (by decide +kernel)

private def tree7365640667 : Cert := (.cap 30169664172041 [])
private theorem member7365640667 : ExtendsTo22 7365640667 :=
  covers_checked (by decide) tree7365640667 (by decide +kernel)

private def tree7365641117 : Cert := (.cap 30169666015361 [])
private theorem member7365641117 : ExtendsTo22 7365641117 :=
  covers_checked (by decide) tree7365641117 (by decide +kernel)

private def tree7365641141 : Cert := (.cap 30169666114049 [])
private theorem member7365641141 : ExtendsTo22 7365641141 :=
  covers_checked (by decide) tree7365641141 (by decide +kernel)

private def tree7365648567 : Cert := (.cap 30169697579521 [])
private theorem member7365648567 : ExtendsTo22 7365648567 :=
  covers_checked (by decide) tree7365648567 (by decide +kernel)

private def tree7365648603 : Cert := (.cap 30169696679945 [])
private theorem member7365648603 : ExtendsTo22 7365648603 :=
  covers_checked (by decide) tree7365648603 (by decide +kernel)

private def tree7365648615 : Cert := (.cap 30169696728129 [])
private theorem member7365648615 : ExtendsTo22 7365648615 :=
  covers_checked (by decide) tree7365648615 (by decide +kernel)

private def tree7365648621 : Cert := (.cap 30169696754753 [[0,6]])
private theorem member7365648621 : ExtendsTo22 7365648621 :=
  covers_checked (by decide) tree7365648621 (by decide +kernel)

private def tree7365648695 : Cert := (.cap 30169697579521 [])
private theorem member7365648695 : ExtendsTo22 7365648695 :=
  covers_checked (by decide) tree7365648695 (by decide +kernel)

private def tree7365648743 : Cert := (.cap 30169697251329 [])
private theorem member7365648743 : ExtendsTo22 7365648743 :=
  covers_checked (by decide) tree7365648743 (by decide +kernel)

private def tree7365648755 : Cert := (.cap 30169697300489 [])
private theorem member7365648755 : ExtendsTo22 7365648755 :=
  covers_checked (by decide) tree7365648755 (by decide +kernel)

private def tree7365648791 : Cert := (.cap 30169697579537 [[4,9]])
private theorem member7365648791 : ExtendsTo22 7365648791 :=
  covers_checked (by decide) tree7365648791 (by decide +kernel)

theorem expand021 : Every ExtendsTo22 suffix021 := by
  intro w listed
  simp only [suffix021,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact member7365421293
  · exact member7365423323
  · exact member7365439707
  · exact member7365510071
  · exact member7365517751
  · exact member7365518231
  · exact member7365518261
  · exact member7365570743
  · exact member7365575351
  · exact member7365575399
  · exact member7365616055
  · exact member7365632439
  · exact member7365640631
  · exact member7365640667
  · exact member7365641117
  · exact member7365641141
  · exact member7365648567
  · exact member7365648603
  · exact member7365648615
  · exact member7365648621
  · exact member7365648695
  · exact member7365648743
  · exact member7365648755
  · exact member7365648791

#print axioms expand021
end Erdos142Interval90.SparseMidpoint.FourSites
