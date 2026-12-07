import FourRankBase

namespace Erdos142Interval90.SparseMidpoint.FourSites
open Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree3988931511 : Cert := (.cap 16338663469202 [])
private theorem member3988931511 : ExtendsTo22 3988931511 :=
  covers_checked (by decide) tree3988931511 (by decide +kernel)

private def tree4678933595 : Cert := (.cap 19164912005121 [])
private theorem member4678933595 : ExtendsTo22 4678933595 :=
  covers_checked (by decide) tree4678933595 (by decide +kernel)

private def tree4792234203 : Cert := (.cap 19628991295490 [])
private theorem member4792234203 : ExtendsTo22 4792234203 :=
  covers_checked (by decide) tree4792234203 (by decide +kernel)

private def tree4792235126 : Cert := (.cap 19628995076097 [])
private theorem member4792235126 : ExtendsTo22 4792235126 :=
  covers_checked (by decide) tree4792235126 (by decide +kernel)

private def tree5053810407 : Cert := (.cap 20700407427083 [])
private theorem member5053810407 : ExtendsTo22 5053810407 :=
  covers_checked (by decide) tree5053810407 (by decide +kernel)

private def tree5202871223 : Cert := (.cap 30107053551617 [])
private theorem member5202871223 : ExtendsTo22 5202871223 :=
  covers_checked (by decide) tree5202871223 (by decide +kernel)

private def tree5203919799 : Cert := (.cap 21315255496705 [])
private theorem member5203919799 : ExtendsTo22 5203919799 :=
  covers_checked (by decide) tree5203919799 (by decide +kernel)

private def tree5203936103 : Cert := (.cap 21315322277889 [])
private theorem member5203936103 : ExtendsTo22 5203936103 :=
  covers_checked (by decide) tree5203936103 (by decide +kernel)

private def tree5204444087 : Cert := (.cap 21317402980353 [])
private theorem member5204444087 : ExtendsTo22 5204444087 :=
  covers_checked (by decide) tree5204444087 (by decide +kernel)

private def tree5204452247 : Cert := (.cap 21317436404225 [])
private theorem member5204452247 : ExtendsTo22 5204452247 :=
  covers_checked (by decide) tree5204452247 (by decide +kernel)

private def tree5204706231 : Cert := (.cap 21318476722189 [])
private theorem member5204706231 : ExtendsTo22 5204706231 :=
  covers_checked (by decide) tree5204706231 (by decide +kernel)

private def tree5218165175 : Cert := (.cap 30169697579537 [[4,9]])
private theorem member5218165175 : ExtendsTo22 5218165175 :=
  covers_checked (by decide) tree5218165175 (by decide +kernel)

private def tree5261996251 : Cert := (.cap 21553136644354 [])
private theorem member5261996251 : ExtendsTo22 5261996251 :=
  covers_checked (by decide) tree5261996251 (by decide +kernel)

private def tree5275478811 : Cert := (.cap 21608361210464 [])
private theorem member5275478811 : ExtendsTo22 5275478811 :=
  covers_checked (by decide) tree5275478811 (by decide +kernel)

private def tree5285274039 : Cert := (.cap 21648482463760 [])
private theorem member5285274039 : ExtendsTo22 5285274039 :=
  covers_checked (by decide) tree5285274039 (by decide +kernel)

private def tree5289138747 : Cert := (.cap 21664312309024 [])
private theorem member5289138747 : ExtendsTo22 5289138747 :=
  covers_checked (by decide) tree5289138747 (by decide +kernel)

private def tree5291170907 : Cert := (.cap 21672636035236 [])
private theorem member5291170907 : ExtendsTo22 5291170907 :=
  covers_checked (by decide) tree5291170907 (by decide +kernel)

private def tree5291175003 : Cert := (.cap 21672652812324 [])
private theorem member5291175003 : ExtendsTo22 5291175003 :=
  covers_checked (by decide) tree5291175003 (by decide +kernel)

private def tree5291203131 : Cert := (.cap 21672768026016 [[7,10]])
private theorem member5291203131 : ExtendsTo22 5291203131 :=
  covers_checked (by decide) tree5291203131 (by decide +kernel)

private def tree5291225307 : Cert := (.cap 21672858859808 [])
private theorem member5291225307 : ExtendsTo22 5291225307 :=
  covers_checked (by decide) tree5291225307 (by decide +kernel)

private def tree5291235387 : Cert := (.cap 21672900146976 [[5,9]])
private theorem member5291235387 : ExtendsTo22 5291235387 :=
  covers_checked (by decide) tree5291235387 (by decide +kernel)

private def tree5493026077 : Cert := (.cap 22499434811393 [])
private theorem member5493026077 : ExtendsTo22 5493026077 :=
  covers_checked (by decide) tree5493026077 (by decide +kernel)

private def tree5579847863 : Cert := (.cap 22855056846874 [])
private theorem member5579847863 : ExtendsTo22 5579847863 :=
  covers_checked (by decide) tree5579847863 (by decide +kernel)

private def tree5596620983 : Cert := (.cap 22923759546642 [])
private theorem member5596620983 : ExtendsTo22 5596620983 :=
  covers_checked (by decide) tree5596620983 (by decide +kernel)

theorem expand005 : Every ExtendsTo22 suffix005 := by
  intro w listed
  simp only [suffix005,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact member3988931511
  · exact member4678933595
  · exact member4792234203
  · exact member4792235126
  · exact member5053810407
  · exact member5202871223
  · exact member5203919799
  · exact member5203936103
  · exact member5204444087
  · exact member5204452247
  · exact member5204706231
  · exact member5218165175
  · exact member5261996251
  · exact member5275478811
  · exact member5285274039
  · exact member5289138747
  · exact member5291170907
  · exact member5291175003
  · exact member5291203131
  · exact member5291225307
  · exact member5291235387
  · exact member5493026077
  · exact member5579847863
  · exact member5596620983

#print axioms expand005
end Erdos142Interval90.SparseMidpoint.FourSites
