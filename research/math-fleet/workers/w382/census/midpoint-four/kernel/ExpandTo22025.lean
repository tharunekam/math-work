import FourRankBase

namespace Erdos142Interval90.SparseMidpoint.FourSites
open Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree7393969978 : Cert := (.cap 30285701030025 [])
private theorem member7393969978 : ExtendsTo22 7393969978 :=
  covers_checked (by decide) tree7393969978 (by decide +kernel)

private def tree7393970026 : Cert := (.cap 30285701226505 [])
private theorem member7393970026 : ExtendsTo22 7393970026 :=
  covers_checked (by decide) tree7393970026 (by decide +kernel)

private def tree7393973358 : Cert := (.cap 30285714874889 [])
private theorem member7393973358 : ExtendsTo22 7393973358 :=
  covers_checked (by decide) tree7393973358 (by decide +kernel)

private def tree7393973986 : Cert := (.cap 30285717446667 [])
private theorem member7393973986 : ExtendsTo22 7393973986 :=
  covers_checked (by decide) tree7393973986 (by decide +kernel)

private def tree7395691419 : Cert := (.cap 30292752052936 [[3,9]])
private theorem member7395691419 : ExtendsTo22 7395691419 :=
  covers_checked (by decide) tree7395691419 (by decide +kernel)

private def tree7395887579 : Cert := (.fork 3 (.cap 30293555523792 []) (.fork 4 (.cap 30293555523784 []) (.fork 6 (.cap 30293555523736 []) (.fork 7 (.cap 30293555523672 []) (.hit 30293555523800)))))
private theorem member7395887579 : ExtendsTo22 7395887579 :=
  covers_checked (by decide) tree7395887579 (by decide +kernel)

private def tree7399127223 : Cert := (.cap 30306825105440 [])
private theorem member7399127223 : ExtendsTo22 7399127223 :=
  covers_checked (by decide) tree7399127223 (by decide +kernel)

private def tree7399203255 : Cert := (.cap 30307136532480 [])
private theorem member7399203255 : ExtendsTo22 7399203255 :=
  covers_checked (by decide) tree7399203255 (by decide +kernel)

private def tree7399237815 : Cert := (.cap 30307278090242 [])
private theorem member7399237815 : ExtendsTo22 7399237815 :=
  covers_checked (by decide) tree7399237815 (by decide +kernel)

private def tree7399237869 : Cert := (.cap 30307278312449 [])
private theorem member7399237869 : ExtendsTo22 7399237869 :=
  covers_checked (by decide) tree7399237869 (by decide +kernel)

private def tree7399512631 : Cert := (.cap 30308403736844 [])
private theorem member7399512631 : ExtendsTo22 7399512631 :=
  covers_checked (by decide) tree7399512631 (by decide +kernel)

private def tree7399651383 : Cert := (.cap 30308972065184 [])
private theorem member7399651383 : ExtendsTo22 7399651383 :=
  covers_checked (by decide) tree7399651383 (by decide +kernel)

private def tree7401091291 : Cert := (.cap 30314869930272 [])
private theorem member7401091291 : ExtendsTo22 7401091291 :=
  covers_checked (by decide) tree7401091291 (by decide +kernel)

private def tree7403067963 : Cert := (.cap 30322966377888 [[7,10]])
private theorem member7403067963 : ExtendsTo22 7403067963 :=
  covers_checked (by decide) tree7403067963 (by decide +kernel)

private def tree7403268327 : Cert := (.cap 30323787067460 [])
private theorem member7403268327 : ExtendsTo22 7403268327 :=
  covers_checked (by decide) tree7403268327 (by decide +kernel)

private def tree7403301101 : Cert := (.cap 30323921309825 [])
private theorem member7403301101 : ExtendsTo22 7403301101 :=
  covers_checked (by decide) tree7403301101 (by decide +kernel)

private def tree7403325623 : Cert := (.cap 30324021751944 [])
private theorem member7403325623 : ExtendsTo22 7403325623 :=
  covers_checked (by decide) tree7403325623 (by decide +kernel)

private def tree7405670619 : Cert := (.cap 30333626857730 [])
private theorem member7405670619 : ExtendsTo22 7405670619 :=
  covers_checked (by decide) tree7405670619 (by decide +kernel)

private def tree7407366363 : Cert := (.cap 30340572625160 [])
private theorem member7407366363 : ExtendsTo22 7407366363 :=
  covers_checked (by decide) tree7407366363 (by decide +kernel)

private def tree7407366811 : Cert := (.cap 30340574458120 [])
private theorem member7407366811 : ExtendsTo22 7407366811 :=
  covers_checked (by decide) tree7407366811 (by decide +kernel)

private def tree7407366867 : Cert := (.cap 30340574687498 [])
private theorem member7407366867 : ExtendsTo22 7407366867 :=
  covers_checked (by decide) tree7407366867 (by decide +kernel)

private def tree7409298717 : Cert := (.fork 2 (.fork 0 (.cap 30348487545488 []) (.fork 4 (.cap 30348487545473 []) (.fork 7 (.cap 30348487545361 []) (.fork 9 (.cap 30348487544977 []) (.hit 30348487545489))))) (.fork 0 (.cap 30348487544980 []) (.fork 4 (.cap 30348487544965 []) (.fork 7 (.cap 30348487544853 []) (.hit 30348487544981)))))
private theorem member7409298717 : ExtendsTo22 7409298717 :=
  covers_checked (by decide) tree7409298717 (by decide +kernel)

private def tree7409349723 : Cert := (.cap 30348696465794 [])
private theorem member7409349723 : ExtendsTo22 7409349723 :=
  covers_checked (by decide) tree7409349723 (by decide +kernel)

private def tree7409426779 : Cert := (.cap 30349012088852 [])
private theorem member7409426779 : ExtendsTo22 7409426779 :=
  covers_checked (by decide) tree7409426779 (by decide +kernel)

theorem expand025 : Every ExtendsTo22 suffix025 := by
  intro w listed
  simp only [suffix025,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact member7393969978
  · exact member7393970026
  · exact member7393973358
  · exact member7393973986
  · exact member7395691419
  · exact member7395887579
  · exact member7399127223
  · exact member7399203255
  · exact member7399237815
  · exact member7399237869
  · exact member7399512631
  · exact member7399651383
  · exact member7401091291
  · exact member7403067963
  · exact member7403268327
  · exact member7403301101
  · exact member7403325623
  · exact member7405670619
  · exact member7407366363
  · exact member7407366811
  · exact member7407366867
  · exact member7409298717
  · exact member7409349723
  · exact member7409426779

#print axioms expand025
end Erdos142Interval90.SparseMidpoint.FourSites
