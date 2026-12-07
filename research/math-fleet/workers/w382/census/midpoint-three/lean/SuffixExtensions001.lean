import SparseEighteenBase

namespace Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree3071729847 : Cert := (.cap 12581805453825 [])
private theorem case3071729847 : ExtendsSuffix 3071729847 :=
  covers_checked (by decide) tree3071729847 (by decide +kernel)

private def tree3071729883 : Cert := (.fork 0 (.cap 12581805600780 []) (.fork 2 (.cap 12581805600777 []) (.fork 3 (.cap 12581805600773 []) (.hit 12581805600781))))
private theorem case3071729883 : ExtendsSuffix 3071729883 :=
  covers_checked (by decide) tree3071729883 (by decide +kernel)

private def tree3071729895 : Cert := (.fork 6 (.cap 12581805650945 []) (.cap 12581805649984 []))
private theorem case3071729895 : ExtendsSuffix 3071729895 :=
  covers_checked (by decide) tree3071729895 (by decide +kernel)

private def tree3071729901 : Cert := (.fork 6 (.cap 12581805675521 []) (.cap 12581805674560 []))
private theorem case3071729901 : ExtendsSuffix 3071729901 :=
  covers_checked (by decide) tree3071729901 (by decide +kernel)

private def tree3071730333 : Cert := (.cap 12581807444097 [])
private theorem case3071730333 : ExtendsSuffix 3071730333 :=
  covers_checked (by decide) tree3071730333 (by decide +kernel)

private def tree3071730396 : Cert := (.cap 12581807702017 [])
private theorem case3071730396 : ExtendsSuffix 3071730396 :=
  covers_checked (by decide) tree3071730396 (by decide +kernel)

private def tree3072099255 : Cert := (.cap 12583318548485 [])
private theorem case3072099255 : ExtendsSuffix 3072099255 :=
  covers_checked (by decide) tree3072099255 (by decide +kernel)

private def tree3073934263 : Cert := (.fork 0 (.fork 2 (.cap 12590834741272 []) (.fork 3 (.cap 12590834741268 []) (.fork 4 (.cap 12590834741260 []) (.hit 12590834741276)))) (.fork 2 (.fork 3 (.cap 12590834741265 []) (.fork 4 (.cap 12590834741257 []) (.hit 12590834741273))) (.fork 3 (.fork 4 (.cap 12590834741253 []) (.hit 12590834741269)) (.hit 12590834741261))))
private theorem case3073934263 : ExtendsSuffix 3073934263 :=
  covers_checked (by decide) tree3073934263 (by decide +kernel)

private def tree3108464877 : Cert := (.cap 12732272136193 [])
private theorem case3108464877 : ExtendsSuffix 3108464877 :=
  covers_checked (by decide) tree3108464877 (by decide +kernel)

private def tree3116489275 : Cert := (.fork 7 (.cap 12765140071456 []) (.cap 12765140070560 []))
private theorem case3116489275 : ExtendsSuffix 3116489275 :=
  covers_checked (by decide) tree3116489275 (by decide +kernel)

private def tree3469826231 : Cert := (.cap 14212408242312 [])
private theorem case3469826231 : ExtendsSuffix 3469826231 :=
  covers_checked (by decide) tree3469826231 (by decide +kernel)

private def tree3520740167 : Cert := (.cap 14420951724032 [])
private theorem case3520740167 : ExtendsSuffix 3520740167 :=
  covers_checked (by decide) tree3520740167 (by decide +kernel)

private def tree3674661303 : Cert := (.cap 32643598741508 [])
private theorem case3674661303 : ExtendsSuffix 3674661303 :=
  covers_checked (by decide) tree3674661303 (by decide +kernel)

private def tree3674695917 : Cert := (.cap 15051554476292 [])
private theorem case3674695917 : ExtendsSuffix 3674695917 :=
  covers_checked (by decide) tree3674695917 (by decide +kernel)

private def tree3675177399 : Cert := (.cap 32645712670724 [])
private theorem case3675177399 : ExtendsSuffix 3675177399 :=
  covers_checked (by decide) tree3675177399 (by decide +kernel)

private def tree3675177435 : Cert := (.fork 2 (.cap 32645712820224 []) (.cap 15053526773764 []))
private theorem case3675177435 : ExtendsSuffix 3675177435 :=
  covers_checked (by decide) tree3675177435 (by decide +kernel)

private def tree3682824411 : Cert := (.fork 8 (.cap 32677034833920 []) (.fork 11 (.cap 32677034832128 []) (.fork 44 (.cap 15084848789760 []) (.hit 32677034834176))))
private theorem case3682824411 : ExtendsSuffix 3682824411 :=
  covers_checked (by decide) tree3682824411 (by decide +kernel)

private def tree3682824558 : Cert := (.cap 15084849390080 [])
private theorem case3682824558 : ExtendsSuffix 3682824558 :=
  covers_checked (by decide) tree3682824558 (by decide +kernel)

private def tree3682840942 : Cert := (.cap 15084916498704 [])
private theorem case3682840942 : ExtendsSuffix 3682840942 :=
  covers_checked (by decide) tree3682840942 (by decide +kernel)

private def tree3692790711 : Cert := (.cap 15125670752260 [])
private theorem case3692790711 : ExtendsSuffix 3692790711 :=
  covers_checked (by decide) tree3692790711 (by decide +kernel)

private def tree3694567863 : Cert := (.cap 15132949966853 [])
private theorem case3694567863 : ExtendsSuffix 3694567863 :=
  covers_checked (by decide) tree3694567863 (by decide +kernel)

private def tree3696952247 : Cert := (.cap 15142716403718 [])
private theorem case3696952247 : ExtendsSuffix 3696952247 :=
  covers_checked (by decide) tree3696952247 (by decide +kernel)

private def tree3696954263 : Cert := (.cap 15142724661316 [])
private theorem case3696954263 : ExtendsSuffix 3696954263 :=
  covers_checked (by decide) tree3696954263 (by decide +kernel)

private def tree3696984759 : Cert := (.cap 15142849573124 [])
private theorem case3696984759 : ExtendsSuffix 3696984759 :=
  covers_checked (by decide) tree3696984759 (by decide +kernel)

theorem allsuffix001 : Every ExtendsSuffix suffix001 := by
  intro u member
  simp only [suffix001,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact case3071729847
  · exact case3071729883
  · exact case3071729895
  · exact case3071729901
  · exact case3071730333
  · exact case3071730396
  · exact case3072099255
  · exact case3073934263
  · exact case3108464877
  · exact case3116489275
  · exact case3469826231
  · exact case3520740167
  · exact case3674661303
  · exact case3674695917
  · exact case3675177399
  · exact case3675177435
  · exact case3682824411
  · exact case3682824558
  · exact case3682840942
  · exact case3692790711
  · exact case3694567863
  · exact case3696952247
  · exact case3696954263
  · exact case3696984759

#print axioms allsuffix001
end Erdos142Interval90.SparseMidpoint
