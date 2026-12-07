import FourRankBase

namespace Erdos142Interval90.SparseMidpoint.FourSites
open Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree6141362651 : Cert := (.cap 25155021420674 [])
private theorem member6141362651 : ExtendsTo22 6141362651 :=
  covers_checked (by decide) tree6141362651 (by decide +kernel)

private def tree6141363054 : Cert := (.cap 25155023070210 [])
private theorem member6141363054 : ExtendsTo22 6141363054 :=
  covers_checked (by decide) tree6141363054 (by decide +kernel)

private def tree6141428151 : Cert := (.cap 25155289706514 [])
private theorem member6141428151 : ExtendsTo22 6141428151 :=
  covers_checked (by decide) tree6141428151 (by decide +kernel)

private def tree6141428187 : Cert := (.cap 25155289854082 [])
private theorem member6141428187 : ExtendsTo22 6141428187 :=
  covers_checked (by decide) tree6141428187 (by decide +kernel)

private def tree6141432282 : Cert := (.cap 25155306627202 [])
private theorem member6141432282 : ExtendsTo22 6141432282 :=
  covers_checked (by decide) tree6141432282 (by decide +kernel)

private def tree6141977015 : Cert := (.cap 25157537853440 [])
private theorem member6141977015 : ExtendsTo22 6141977015 :=
  covers_checked (by decide) tree6141977015 (by decide +kernel)

private def tree6143143191 : Cert := (.cap 25162314510464 [])
private theorem member6143143191 : ExtendsTo22 6143143191 :=
  covers_checked (by decide) tree6143143191 (by decide +kernel)

private def tree6143177543 : Cert := (.cap 25162455217160 [])
private theorem member6143177543 : ExtendsTo22 6143177543 :=
  covers_checked (by decide) tree6143177543 (by decide +kernel)

private def tree6143427438 : Cert := (.cap 25163478787082 [])
private theorem member6143427438 : ExtendsTo22 6143427438 :=
  covers_checked (by decide) tree6143427438 (by decide +kernel)

private def tree6143427899 : Cert := (.cap 25163480674346 [])
private theorem member6143427899 : ExtendsTo22 6143427899 :=
  covers_checked (by decide) tree6143427899 (by decide +kernel)

private def tree6143443383 : Cert := (.cap 25163544096778 [])
private theorem member6143443383 : ExtendsTo22 6143443383 :=
  covers_checked (by decide) tree6143443383 (by decide +kernel)

private def tree6143443419 : Cert := (.cap 25163544246403 [[1,7]])
private theorem member6143443419 : ExtendsTo22 6143443419 :=
  covers_checked (by decide) tree6143443419 (by decide +kernel)

private def tree6143444427 : Cert := (.cap 25163548373123 [])
private theorem member6143444427 : ExtendsTo22 6143444427 :=
  covers_checked (by decide) tree6143444427 (by decide +kernel)

private def tree6143459639 : Cert := (.cap 25163610681354 [])
private theorem member6143459639 : ExtendsTo22 6143459639 :=
  covers_checked (by decide) tree6143459639 (by decide +kernel)

private def tree6143459643 : Cert := (.cap 25163610698754 [])
private theorem member6143459643 : ExtendsTo22 6143459643 :=
  covers_checked (by decide) tree6143459643 (by decide +kernel)

private def tree6143459675 : Cert := (.cap 25163610832002 [[7,10]])
private theorem member6143459675 : ExtendsTo22 6143459675 :=
  covers_checked (by decide) tree6143459675 (by decide +kernel)

private def tree6143459687 : Cert := (.cap 25163610878986 [])
private theorem member6143459687 : ExtendsTo22 6143459687 :=
  covers_checked (by decide) tree6143459687 (by decide +kernel)

private def tree6143459691 : Cert := (.cap 25163610895362 [])
private theorem member6143459691 : ExtendsTo22 6143459691 :=
  covers_checked (by decide) tree6143459691 (by decide +kernel)

private def tree6143459693 : Cert := (.cap 25163610903554 [])
private theorem member6143459693 : ExtendsTo22 6143459693 :=
  covers_checked (by decide) tree6143459693 (by decide +kernel)

private def tree6143459694 : Cert := (.cap 25163610907650 [])
private theorem member6143459694 : ExtendsTo22 6143459694 :=
  covers_checked (by decide) tree6143459694 (by decide +kernel)

private def tree6143459699 : Cert := (.cap 25163610930186 [[10,11]])
private theorem member6143459699 : ExtendsTo22 6143459699 :=
  covers_checked (by decide) tree6143459699 (by decide +kernel)

private def tree6143459766 : Cert := (.cap 25163611201562 [])
private theorem member6143459766 : ExtendsTo22 6143459766 :=
  covers_checked (by decide) tree6143459766 (by decide +kernel)

private def tree6143459790 : Cert := (.cap 25163611302018 [])
private theorem member6143459790 : ExtendsTo22 6143459790 :=
  covers_checked (by decide) tree6143459790 (by decide +kernel)

private def tree6143459802 : Cert := (.cap 25163611351170 [])
private theorem member6143459802 : ExtendsTo22 6143459802 :=
  covers_checked (by decide) tree6143459802 (by decide +kernel)

theorem expand008 : Every ExtendsTo22 suffix008 := by
  intro w listed
  simp only [suffix008,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact member6141362651
  · exact member6141363054
  · exact member6141428151
  · exact member6141428187
  · exact member6141432282
  · exact member6141977015
  · exact member6143143191
  · exact member6143177543
  · exact member6143427438
  · exact member6143427899
  · exact member6143443383
  · exact member6143443419
  · exact member6143444427
  · exact member6143459639
  · exact member6143459643
  · exact member6143459675
  · exact member6143459687
  · exact member6143459691
  · exact member6143459693
  · exact member6143459694
  · exact member6143459699
  · exact member6143459766
  · exact member6143459790
  · exact member6143459802

#print axioms expand008
end Erdos142Interval90.SparseMidpoint.FourSites
