import FourRankBase

namespace Erdos142Interval90.SparseMidpoint.FourSites
open Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree7970078939 : Cert := (.cap 32645443336450 [])
private theorem member7970078939 : ExtendsTo22 7970078939 :=
  covers_checked (by decide) tree7970078939 (by decide +kernel)

private def tree7970078951 : Cert := (.cap 32645443383564 [])
private theorem member7970078951 : ExtendsTo22 7970078951 :=
  covers_checked (by decide) tree7970078951 (by decide +kernel)

private def tree7970078957 : Cert := (.cap 32645443410180 [])
private theorem member7970078957 : ExtendsTo22 7970078957 :=
  covers_checked (by decide) tree7970078957 (by decide +kernel)

private def tree7970079901 : Cert := (.cap 32645447277312 [])
private theorem member7970079901 : ExtendsTo22 7970079901 :=
  covers_checked (by decide) tree7970079901 (by decide +kernel)

private def tree7970111927 : Cert := (.cap 32645712670722 [])
private theorem member7970111927 : ExtendsTo22 7970111927 :=
  covers_checked (by decide) tree7970111927 (by decide +kernel)

private def tree7970111963 : Cert := (.cap 32645712820224 [])
private theorem member7970111963 : ExtendsTo22 7970111963 :=
  covers_checked (by decide) tree7970111963 (by decide +kernel)

private def tree7970128311 : Cert := (.cap 32645712670753 [])
private theorem member7970128311 : ExtendsTo22 7970128311 :=
  covers_checked (by decide) tree7970128311 (by decide +kernel)

private def tree7970128347 : Cert := (.cap 32645712820241 [[0,26]])
private theorem member7970128347 : ExtendsTo22 7970128347 :=
  covers_checked (by decide) tree7970128347 (by decide +kernel)

private def tree7970144439 : Cert := (.cap 32645712670976 [])
private theorem member7970144439 : ExtendsTo22 7970144439 :=
  covers_checked (by decide) tree7970144439 (by decide +kernel)

private def tree7970144475 : Cert := (.cap 32645712820480 [])
private theorem member7970144475 : ExtendsTo22 7970144475 :=
  covers_checked (by decide) tree7970144475 (by decide +kernel)

private def tree7970144487 : Cert := (.cap 32645711820044 [[3,8]])
private theorem member7970144487 : ExtendsTo22 7970144487 :=
  covers_checked (by decide) tree7970144487 (by decide +kernel)

private def tree7970144493 : Cert := (.cap 32645711846661 [[2,10],[8,11]])
private theorem member7970144493 : ExtendsTo22 7970144493 :=
  covers_checked (by decide) tree7970144493 (by decide +kernel)

private def tree7970144567 : Cert := (.cap 32645712670752 [])
private theorem member7970144567 : ExtendsTo22 7970144567 :=
  covers_checked (by decide) tree7970144567 (by decide +kernel)

private def tree7970144571 : Cert := (.cap 32645712162848 [])
private theorem member7970144571 : ExtendsTo22 7970144571 :=
  covers_checked (by decide) tree7970144571 (by decide +kernel)

private def tree7970144603 : Cert := (.cap 32645712820224 [])
private theorem member7970144603 : ExtendsTo22 7970144603 :=
  covers_checked (by decide) tree7970144603 (by decide +kernel)

private def tree7970144615 : Cert := (.cap 32645712343052 [])
private theorem member7970144615 : ExtendsTo22 7970144615 :=
  covers_checked (by decide) tree7970144615 (by decide +kernel)

private def tree7970144619 : Cert := (.cap 32645712359684 [])
private theorem member7970144619 : ExtendsTo22 7970144619 :=
  covers_checked (by decide) tree7970144619 (by decide +kernel)

private def tree7970144621 : Cert := (.cap 32645712367621 [])
private theorem member7970144621 : ExtendsTo22 7970144621 :=
  covers_checked (by decide) tree7970144621 (by decide +kernel)

private def tree7970144622 : Cert := (.cap 32645712371716 [])
private theorem member7970144622 : ExtendsTo22 7970144622 :=
  covers_checked (by decide) tree7970144622 (by decide +kernel)

private def tree7970144627 : Cert := (.cap 32645712394242 [])
private theorem member7970144627 : ExtendsTo22 7970144627 :=
  covers_checked (by decide) tree7970144627 (by decide +kernel)

private def tree7970144663 : Cert := (.cap 32645712670736 [])
private theorem member7970144663 : ExtendsTo22 7970144663 :=
  covers_checked (by decide) tree7970144663 (by decide +kernel)

private def tree7970144667 : Cert := (.cap 32645712820224 [])
private theorem member7970144667 : ExtendsTo22 7970144667 :=
  covers_checked (by decide) tree7970144667 (by decide +kernel)

private def tree7970144669 : Cert := (.cap 32645712566273 [])
private theorem member7970144669 : ExtendsTo22 7970144669 :=
  covers_checked (by decide) tree7970144669 (by decide +kernel)

private def tree7970144679 : Cert := (.cap 32645712670732 [])
private theorem member7970144679 : ExtendsTo22 7970144679 :=
  covers_checked (by decide) tree7970144679 (by decide +kernel)

theorem expand040 : Every ExtendsTo22 suffix040 := by
  intro w listed
  simp only [suffix040,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact member7970078939
  · exact member7970078951
  · exact member7970078957
  · exact member7970079901
  · exact member7970111927
  · exact member7970111963
  · exact member7970128311
  · exact member7970128347
  · exact member7970144439
  · exact member7970144475
  · exact member7970144487
  · exact member7970144493
  · exact member7970144567
  · exact member7970144571
  · exact member7970144603
  · exact member7970144615
  · exact member7970144619
  · exact member7970144621
  · exact member7970144622
  · exact member7970144627
  · exact member7970144663
  · exact member7970144667
  · exact member7970144669
  · exact member7970144679

#print axioms expand040
end Erdos142Interval90.SparseMidpoint.FourSites
