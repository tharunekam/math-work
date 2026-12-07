import FourRankBase

namespace Erdos142Interval90.SparseMidpoint.FourSites
open Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree3071729847 : Cert := (.cap 12581805453825 [])
private theorem member3071729847 : ExtendsTo22 3071729847 :=
  covers_checked (by decide) tree3071729847 (by decide +kernel)

private def tree3071729883 : Cert := (.cap 12581805600781 [])
private theorem member3071729883 : ExtendsTo22 3071729883 :=
  covers_checked (by decide) tree3071729883 (by decide +kernel)

private def tree3071729895 : Cert := (.cap 12581805651009 [])
private theorem member3071729895 : ExtendsTo22 3071729895 :=
  covers_checked (by decide) tree3071729895 (by decide +kernel)

private def tree3071729901 : Cert := (.cap 12581805675585 [])
private theorem member3071729901 : ExtendsTo22 3071729901 :=
  covers_checked (by decide) tree3071729901 (by decide +kernel)

private def tree3071730333 : Cert := (.cap 12581807444097 [])
private theorem member3071730333 : ExtendsTo22 3071730333 :=
  covers_checked (by decide) tree3071730333 (by decide +kernel)

private def tree3071730396 : Cert := (.cap 12581807702017 [])
private theorem member3071730396 : ExtendsTo22 3071730396 :=
  covers_checked (by decide) tree3071730396 (by decide +kernel)

private def tree3072099255 : Cert := (.cap 12583318548485 [])
private theorem member3072099255 : ExtendsTo22 3072099255 :=
  covers_checked (by decide) tree3072099255 (by decide +kernel)

private def tree3073934263 : Cert := (.fork 0 (.cap 12590834741276 []) (.fork 2 (.cap 12590834741273 []) (.fork 3 (.cap 12590834741269 []) (.fork 4 (.cap 12590834741261 []) (.hit 12590834741277)))))
private theorem member3073934263 : ExtendsTo22 3073934263 :=
  covers_checked (by decide) tree3073934263 (by decide +kernel)

private def tree3108464877 : Cert := (.cap 12732272136193 [])
private theorem member3108464877 : ExtendsTo22 3108464877 :=
  covers_checked (by decide) tree3108464877 (by decide +kernel)

private def tree3116489275 : Cert := (.cap 12765140071584 [])
private theorem member3116489275 : ExtendsTo22 3116489275 :=
  covers_checked (by decide) tree3116489275 (by decide +kernel)

private def tree3469826231 : Cert := (.cap 14212408242312 [])
private theorem member3469826231 : ExtendsTo22 3469826231 :=
  covers_checked (by decide) tree3469826231 (by decide +kernel)

private def tree3520740167 : Cert := (.cap 14420951724032 [])
private theorem member3520740167 : ExtendsTo22 3520740167 :=
  covers_checked (by decide) tree3520740167 (by decide +kernel)

private def tree3674661303 : Cert := (.cap 32643598741508 [])
private theorem member3674661303 : ExtendsTo22 3674661303 :=
  covers_checked (by decide) tree3674661303 (by decide +kernel)

private def tree3674695917 : Cert := (.cap 15051554476292 [])
private theorem member3674695917 : ExtendsTo22 3674695917 :=
  covers_checked (by decide) tree3674695917 (by decide +kernel)

private def tree3675177399 : Cert := (.cap 32645712670724 [])
private theorem member3675177399 : ExtendsTo22 3675177399 :=
  covers_checked (by decide) tree3675177399 (by decide +kernel)

private def tree3675177435 : Cert := (.cap 32645712820228 [])
private theorem member3675177435 : ExtendsTo22 3675177435 :=
  covers_checked (by decide) tree3675177435 (by decide +kernel)

private def tree3682824411 : Cert := (.cap 32677034834176 [])
private theorem member3682824411 : ExtendsTo22 3682824411 :=
  covers_checked (by decide) tree3682824411 (by decide +kernel)

private def tree3682824558 : Cert := (.cap 15084849390080 [])
private theorem member3682824558 : ExtendsTo22 3682824558 :=
  covers_checked (by decide) tree3682824558 (by decide +kernel)

private def tree3682840942 : Cert := (.cap 15084916498704 [])
private theorem member3682840942 : ExtendsTo22 3682840942 :=
  covers_checked (by decide) tree3682840942 (by decide +kernel)

private def tree3692790711 : Cert := (.cap 15125670752260 [])
private theorem member3692790711 : ExtendsTo22 3692790711 :=
  covers_checked (by decide) tree3692790711 (by decide +kernel)

private def tree3694567863 : Cert := (.cap 15132949966853 [])
private theorem member3694567863 : ExtendsTo22 3694567863 :=
  covers_checked (by decide) tree3694567863 (by decide +kernel)

private def tree3696952247 : Cert := (.cap 15142716403718 [])
private theorem member3696952247 : ExtendsTo22 3696952247 :=
  covers_checked (by decide) tree3696952247 (by decide +kernel)

private def tree3696954263 : Cert := (.cap 15142724661316 [])
private theorem member3696954263 : ExtendsTo22 3696954263 :=
  covers_checked (by decide) tree3696954263 (by decide +kernel)

private def tree3696984759 : Cert := (.cap 15142849573124 [])
private theorem member3696984759 : ExtendsTo22 3696984759 :=
  covers_checked (by decide) tree3696984759 (by decide +kernel)

theorem expand001 : Every ExtendsTo22 suffix001 := by
  intro w listed
  simp only [suffix001,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact member3071729847
  · exact member3071729883
  · exact member3071729895
  · exact member3071729901
  · exact member3071730333
  · exact member3071730396
  · exact member3072099255
  · exact member3073934263
  · exact member3108464877
  · exact member3116489275
  · exact member3469826231
  · exact member3520740167
  · exact member3674661303
  · exact member3674695917
  · exact member3675177399
  · exact member3675177435
  · exact member3682824411
  · exact member3682824558
  · exact member3682840942
  · exact member3692790711
  · exact member3694567863
  · exact member3696952247
  · exact member3696954263
  · exact member3696984759

#print axioms expand001
end Erdos142Interval90.SparseMidpoint.FourSites
