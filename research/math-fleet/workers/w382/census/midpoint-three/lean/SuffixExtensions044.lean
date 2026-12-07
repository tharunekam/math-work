import SparseEighteenBase

namespace Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree7977791706 : Cert := (.fork 8 (.cap 32677034833920 []) (.fork 11 (.cap 32677034832128 []) (.fork 12 (.cap 32677034830080 []) (.hit 32677034834176))))
private theorem case7977791706 : ExtendsSuffix 7977791706 :=
  covers_checked (by decide) tree7977791706 (by decide +kernel)

private def tree7977807927 : Cert := (.fork 5 (.cap 32677101269760 []) (.cap 32677101269280 []))
private theorem case7977807927 : ExtendsSuffix 7977807927 :=
  covers_checked (by decide) tree7977807927 (by decide +kernel)

private def tree7977807931 : Cert := (.fork 8 (.cap 32677101286912 []) (.fork 9 (.cap 32677101286656 []) (.fork 10 (.cap 32677101286144 []) (.hit 32677101287168))))
private theorem case7977807931 : ExtendsSuffix 7977807931 :=
  covers_checked (by decide) tree7977807931 (by decide +kernel)

private def tree7977807963 : Cert := (.fork 10 (.cap 32677101418752 []) (.cap 32677101417728 []))
private theorem case7977807963 : ExtendsSuffix 7977807963 :=
  covers_checked (by decide) tree7977807963 (by decide +kernel)

private def tree7977807975 : Cert := (.fork 8 (.fork 4 (.cap 32677101466656 []) (.fork 5 (.cap 32677101466640 []) (.fork 10 (.cap 32677101465648 []) (.hit 32677101466672)))) (.fork 4 (.cap 32677101465888 []) (.fork 5 (.cap 32677101465872 []) (.hit 32677101465904))))
private theorem case7977807975 : ExtendsSuffix 7977807975 :=
  covers_checked (by decide) tree7977807975 (by decide +kernel)

private def tree7977807979 : Cert := (.fork 4 (.cap 32677101483264 []) (.fork 8 (.cap 32677101483024 []) (.fork 10 (.cap 32677101482256 []) (.hit 32677101483280))))
private theorem case7977807979 : ExtendsSuffix 7977807979 :=
  covers_checked (by decide) tree7977807979 (by decide +kernel)

private def tree7977807981 : Cert := (.fork 8 (.fork 4 (.fork 2 (.cap 32677101493248 []) (.fork 10 (.cap 32677101492228 []) (.fork 11 (.cap 32677101491204 []) (.hit 32677101493252)))) (.fork 2 (.cap 32677101491216 []) (.fork 10 (.cap 32677101490196 []) (.hit 32677101491220)))) (.fork 2 (.cap 32677101490448 []) (.fork 4 (.cap 32677101490436 []) (.hit 32677101490452))))
private theorem case7977807981 : ExtendsSuffix 7977807981 :=
  covers_checked (by decide) tree7977807981 (by decide +kernel)

private def tree7977807982 : Cert := (.fork 4 (.cap 32677101495552 []) (.fork 8 (.cap 32677101495312 []) (.fork 10 (.cap 32677101494544 []) (.hit 32677101495568))))
private theorem case7977807982 : ExtendsSuffix 7977807982 :=
  covers_checked (by decide) tree7977807982 (by decide +kernel)

private def tree7977807987 : Cert := (.fork 10 (.fork 5 (.cap 32677101517056 []) (.fork 8 (.cap 32677101516832 []) (.fork 11 (.cap 32677101515040 []) (.hit 32677101517088)))) (.fork 5 (.cap 32677101516032 []) (.fork 8 (.cap 32677101515808 []) (.hit 32677101516064))))
private theorem case7977807987 : ExtendsSuffix 7977807987 :=
  covers_checked (by decide) tree7977807987 (by decide +kernel)

private def tree7977807990 : Cert := (.fork 8 (.fork 5 (.cap 32677101530112 []) (.fork 10 (.cap 32677101529120 []) (.fork 11 (.cap 32677101528096 []) (.hit 32677101530144)))) (.fork 5 (.cap 32677101528320 []) (.fork 10 (.cap 32677101527328 []) (.hit 32677101528352))))
private theorem case7977807990 : ExtendsSuffix 7977807990 :=
  covers_checked (by decide) tree7977807990 (by decide +kernel)

private def tree7977863022 : Cert := (.fork 2 (.fork 0 (.cap 32677326938400 []) (.fork 5 (.cap 32677326938369 []) (.fork 8 (.cap 32677326938145 []) (.hit 32677326938401)))) (.fork 0 (.cap 32677326938148 []) (.fork 5 (.cap 32677326938117 []) (.hit 32677326938149))))
private theorem case7977863022 : ExtendsSuffix 7977863022 :=
  covers_checked (by decide) tree7977863022 (by decide +kernel)

private def tree7977976283 : Cert := (.cap 32677790857216 [])
private theorem case7977976283 : ExtendsSuffix 7977976283 :=
  covers_checked (by decide) tree7977976283 (by decide +kernel)

private def tree7978008923 : Cert := (.cap 32677924550688 [])
private theorem case7978008923 : ExtendsSuffix 7978008923 :=
  covers_checked (by decide) tree7978008923 (by decide +kernel)

private def tree7978041563 : Cert := (.cap 32678058244352 [])
private theorem case7978041563 : ExtendsSuffix 7978041563 :=
  covers_checked (by decide) tree7978041563 (by decide +kernel)

theorem allsuffix044 : Every ExtendsSuffix suffix044 := by
  intro u member
  simp only [suffix044,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact case7977791706
  · exact case7977807927
  · exact case7977807931
  · exact case7977807963
  · exact case7977807975
  · exact case7977807979
  · exact case7977807981
  · exact case7977807982
  · exact case7977807987
  · exact case7977807990
  · exact case7977863022
  · exact case7977976283
  · exact case7978008923
  · exact case7978041563

#print axioms allsuffix044
end Erdos142Interval90.SparseMidpoint
