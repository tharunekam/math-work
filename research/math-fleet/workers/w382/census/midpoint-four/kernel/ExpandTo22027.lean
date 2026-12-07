import FourRankBase

namespace Erdos142Interval90.SparseMidpoint.FourSites
open Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree7701709275 : Cert := (.cap 32645712820224 [])
private theorem member7701709275 : ExtendsTo22 7701709275 :=
  covers_checked (by decide) tree7701709275 (by decide +kernel)

private def tree7705057851 : Cert := (.fork 2 (.cap 31559916959008 []) (.fork 5 (.cap 31559916958980 []) (.fork 8 (.cap 31559916958756 []) (.fork 10 (.cap 31559916957988 []) (.hit 31559916959012)))))
private theorem member7705057851 : ExtendsTo22 7705057851 :=
  covers_checked (by decide) tree7705057851 (by decide +kernel)

private def tree7709356251 : Cert := (.cap 32677034834176 [])
private theorem member7709356251 : ExtendsTo22 7709356251 :=
  covers_checked (by decide) tree7709356251 (by decide +kernel)

private def tree7709614299 : Cert := (.cap 31578580171008 [])
private theorem member7709614299 : ExtendsTo22 7709614299 :=
  covers_checked (by decide) tree7709614299 (by decide +kernel)

private def tree7710646455 : Cert := (.cap 31582807879968 [])
private theorem member7710646455 : ExtendsTo22 7710646455 :=
  covers_checked (by decide) tree7710646455 (by decide +kernel)

private def tree7718942903 : Cert := (.cap 31616790130698 [])
private theorem member7718942903 : ExtendsTo22 7718942903 :=
  covers_checked (by decide) tree7718942903 (by decide +kernel)

private def tree7719322551 : Cert := (.cap 31618345168902 [])
private theorem member7719322551 : ExtendsTo22 7719322551 :=
  covers_checked (by decide) tree7719322551 (by decide +kernel)

private def tree7721099703 : Cert := (.cap 31625624383491 [])
private theorem member7721099703 : ExtendsTo22 7721099703 :=
  covers_checked (by decide) tree7721099703 (by decide +kernel)

private def tree7727298743 : Cert := (.cap 31651015651338 [])
private theorem member7727298743 : ExtendsTo22 7727298743 :=
  covers_checked (by decide) tree7727298743 (by decide +kernel)

private def tree7727331383 : Cert := (.cap 31651149344906 [])
private theorem member7727331383 : ExtendsTo22 7727331383 :=
  covers_checked (by decide) tree7727331383 (by decide +kernel)

private def tree7727331387 : Cert := (.cap 31651149362307 [[7,10]])
private theorem member7727331387 : ExtendsTo22 7727331387 :=
  covers_checked (by decide) tree7727331387 (by decide +kernel)

private def tree7734747575 : Cert := (.cap 31681526067202 [])
private theorem member7734747575 : ExtendsTo22 7734747575 :=
  covers_checked (by decide) tree7734747575 (by decide +kernel)

private def tree7734782135 : Cert := (.cap 31681667625218 [])
private theorem member7734782135 : ExtendsTo22 7734782135 :=
  covers_checked (by decide) tree7734782135 (by decide +kernel)

private def tree7734782189 : Cert := (.cap 31681667847296 [])
private theorem member7734782189 : ExtendsTo22 7734782189 :=
  covers_checked (by decide) tree7734782189 (by decide +kernel)

private def tree7735263671 : Cert := (.cap 31683639996418 [])
private theorem member7735263671 : ExtendsTo22 7735263671 :=
  covers_checked (by decide) tree7735263671 (by decide +kernel)

private def tree7735263707 : Cert := (.cap 31683640143888 [])
private theorem member7735263707 : ExtendsTo22 7735263707 :=
  covers_checked (by decide) tree7735263707 (by decide +kernel)

private def tree7735716023 : Cert := (.cap 31685492830466 [])
private theorem member7735716023 : ExtendsTo22 7735716023 :=
  covers_checked (by decide) tree7735716023 (by decide +kernel)

private def tree7735779767 : Cert := (.cap 31685753925635 [])
private theorem member7735779767 : ExtendsTo22 7735779767 :=
  covers_checked (by decide) tree7735779767 (by decide +kernel)

private def tree7735814327 : Cert := (.cap 31685895483650 [])
private theorem member7735814327 : ExtendsTo22 7735814327 :=
  covers_checked (by decide) tree7735814327 (by decide +kernel)

private def tree7736034231 : Cert := (.fork 0 (.cap 31686796210198 []) (.fork 1 (.cap 31686796210197 []) (.fork 2 (.cap 31686796210195 []) (.fork 4 (.cap 31686796210183 []) (.hit 31686796210199)))))
private theorem member7736034231 : ExtendsTo22 7736034231 :=
  covers_checked (by decide) tree7736034231 (by decide +kernel)

private def tree7736036211 : Cert := (.fork 2 (.fork 0 (.cap 31686804320402 []) (.fork 1 (.cap 31686804320401 []) (.fork 4 (.cap 31686804320387 []) (.fork 7 (.cap 31686804320275 []) (.hit 31686804320403))))) (.fork 0 (.cap 31686804320278 []) (.fork 1 (.cap 31686804320277 []) (.fork 4 (.cap 31686804320263 []) (.hit 31686804320279)))))
private theorem member7736036211 : ExtendsTo22 7736036211 :=
  covers_checked (by decide) tree7736036211 (by decide +kernel)

private def tree7736099511 : Cert := (.cap 31687063597334 [[4,8]])
private theorem member7736099511 : ExtendsTo22 7736099511 :=
  covers_checked (by decide) tree7736099511 (by decide +kernel)

private def tree7736099559 : Cert := (.cap 31687063793694 [[1,2,3,4]])
private theorem member7736099559 : ExtendsTo22 7736099559 :=
  covers_checked (by decide) tree7736099559 (by decide +kernel)

private def tree7736101431 : Cert := (.cap 31687071461654 [[4,8]])
private theorem member7736101431 : ExtendsTo22 7736101431 :=
  covers_checked (by decide) tree7736101431 (by decide +kernel)

theorem expand027 : Every ExtendsTo22 suffix027 := by
  intro w listed
  simp only [suffix027,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact member7701709275
  · exact member7705057851
  · exact member7709356251
  · exact member7709614299
  · exact member7710646455
  · exact member7718942903
  · exact member7719322551
  · exact member7721099703
  · exact member7727298743
  · exact member7727331383
  · exact member7727331387
  · exact member7734747575
  · exact member7734782135
  · exact member7734782189
  · exact member7735263671
  · exact member7735263707
  · exact member7735716023
  · exact member7735779767
  · exact member7735814327
  · exact member7736034231
  · exact member7736036211
  · exact member7736099511
  · exact member7736099559
  · exact member7736101431

#print axioms expand027
end Erdos142Interval90.SparseMidpoint.FourSites
