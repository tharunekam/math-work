import FourRankBase

namespace Erdos142Interval90.SparseMidpoint.FourSites
open Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree6895886775 : Cert := (.cap 32643598741504 [])
private theorem member6895886775 : ExtendsTo22 6895886775 :=
  covers_checked (by decide) tree6895886775 (by decide +kernel)

private def tree6896402871 : Cert := (.cap 32645712670728 [])
private theorem member6896402871 : ExtendsTo22 6896402871 :=
  covers_checked (by decide) tree6896402871 (by decide +kernel)

private def tree6896402907 : Cert := (.cap 32645712820224 [])
private theorem member6896402907 : ExtendsTo22 6896402907 :=
  covers_checked (by decide) tree6896402907 (by decide +kernel)

private def tree6904049883 : Cert := (.cap 32677034834184 [[3,8]])
private theorem member6904049883 : ExtendsTo22 6904049883 :=
  covers_checked (by decide) tree6904049883 (by decide +kernel)

private def tree6914016183 : Cert := (.cap 28319810285581 [])
private theorem member6914016183 : ExtendsTo22 6914016183 :=
  covers_checked (by decide) tree6914016183 (by decide +kernel)

private def tree6915793335 : Cert := (.cap 28327089500169 [])
private theorem member6915793335 : ExtendsTo22 6915793335 :=
  covers_checked (by decide) tree6915793335 (by decide +kernel)

private def tree6929365175 : Cert := (.cap 28382679757056 [])
private theorem member6929365175 : ExtendsTo22 6929365175 :=
  covers_checked (by decide) tree6929365175 (by decide +kernel)

private def tree6929441207 : Cert := (.cap 28382991183872 [])
private theorem member6929441207 : ExtendsTo22 6929441207 :=
  covers_checked (by decide) tree6929441207 (by decide +kernel)

private def tree6929475767 : Cert := (.cap 28383132741890 [])
private theorem member6929475767 : ExtendsTo22 6929475767 :=
  covers_checked (by decide) tree6929475767 (by decide +kernel)

private def tree6929475821 : Cert := (.cap 28383132963841 [])
private theorem member6929475821 : ExtendsTo22 6929475821 :=
  covers_checked (by decide) tree6929475821 (by decide +kernel)

private def tree6929957303 : Cert := (.cap 28385105113096 [])
private theorem member6929957303 : ExtendsTo22 6929957303 :=
  covers_checked (by decide) tree6929957303 (by decide +kernel)

private def tree6929957339 : Cert := (.cap 28385105260560 [])
private theorem member6929957339 : ExtendsTo22 6929957339 :=
  covers_checked (by decide) tree6929957339 (by decide +kernel)

private def tree6937598619 : Cert := (.cap 28416403943816 [])
private theorem member6937598619 : ExtendsTo22 6937598619 :=
  covers_checked (by decide) tree6937598619 (by decide +kernel)

private def tree6937604315 : Cert := (.cap 28416427276296 [])
private theorem member6937604315 : ExtendsTo22 6937604315 :=
  covers_checked (by decide) tree6937604315 (by decide +kernel)

private def tree6937604763 : Cert := (.cap 28416429109512 [])
private theorem member6937604763 : ExtendsTo22 6937604763 :=
  covers_checked (by decide) tree6937604763 (by decide +kernel)

private def tree6937604819 : Cert := (.cap 28416429338634 [])
private theorem member6937604819 : ExtendsTo22 6937604819 :=
  covers_checked (by decide) tree6937604819 (by decide +kernel)

private def tree6939536669 : Cert := (.fork 0 (.cap 28424342196880 []) (.fork 4 (.cap 28424342196865 []) (.fork 7 (.cap 28424342196753 []) (.fork 9 (.cap 28424342196369 []) (.hit 28424342196881)))))
private theorem member6939536669 : ExtendsTo22 6939536669 :=
  covers_checked (by decide) tree6939536669 (by decide +kernel)

private def tree6939652455 : Cert := (.cap 28424816457008 [[8,10]])
private theorem member6939652455 : ExtendsTo22 6939652455 :=
  covers_checked (by decide) tree6939652455 (by decide +kernel)

private def tree6939652459 : Cert := (.cap 28424816472336 [])
private theorem member6939652459 : ExtendsTo22 6939652459 :=
  covers_checked (by decide) tree6939652459 (by decide +kernel)

private def tree6939652461 : Cert := (.cap 28424816480532 [])
private theorem member6939652461 : ExtendsTo22 6939652461 :=
  covers_checked (by decide) tree6939652461 (by decide +kernel)

private def tree6939652462 : Cert := (.cap 28424816484625 [])
private theorem member6939652462 : ExtendsTo22 6939652462 :=
  covers_checked (by decide) tree6939652462 (by decide +kernel)

private def tree6939664731 : Cert := (.cap 28424866738196 [])
private theorem member6939664731 : ExtendsTo22 6939664731 :=
  covers_checked (by decide) tree6939664731 (by decide +kernel)

private def tree7041480215 : Cert := (.fork 4 (.cap 28841902961312 []) (.fork 5 (.cap 28841902961296 []) (.fork 7 (.cap 28841902961200 []) (.fork 9 (.cap 28841902960816 []) (.hit 28841902961328)))))
private theorem member7041480215 : ExtendsTo22 7041480215 :=
  covers_checked (by decide) tree7041480215 (by decide +kernel)

private def tree7041480219 : Cert := (.cap 28841902977664 [])
private theorem member7041480219 : ExtendsTo22 7041480219 :=
  covers_checked (by decide) tree7041480219 (by decide +kernel)

theorem expand013 : Every ExtendsTo22 suffix013 := by
  intro w listed
  simp only [suffix013,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact member6895886775
  · exact member6896402871
  · exact member6896402907
  · exact member6904049883
  · exact member6914016183
  · exact member6915793335
  · exact member6929365175
  · exact member6929441207
  · exact member6929475767
  · exact member6929475821
  · exact member6929957303
  · exact member6929957339
  · exact member6937598619
  · exact member6937604315
  · exact member6937604763
  · exact member6937604819
  · exact member6939536669
  · exact member6939652455
  · exact member6939652459
  · exact member6939652461
  · exact member6939652462
  · exact member6939664731
  · exact member7041480215
  · exact member7041480219

#print axioms expand013
end Erdos142Interval90.SparseMidpoint.FourSites
