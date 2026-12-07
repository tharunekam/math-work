import FourRankBase

namespace Erdos142Interval90.SparseMidpoint.FourSites
open Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree767932599 : Cert := (.cap 3145451925504 [])
private theorem member767932599 : ExtendsTo22 767932599 :=
  covers_checked (by decide) tree767932599 (by decide +kernel)

private def tree994535661 : Cert := (.cap 4073618067457 [])
private theorem member994535661 : ExtendsTo22 994535661 :=
  covers_checked (by decide) tree994535661 (by decide +kernel)

private def tree1535865198 : Cert := (.cap 6290903851008 [])
private theorem member1535865198 : ExtendsTo22 1535865198 :=
  covers_checked (by decide) tree1535865198 (by decide +kernel)

private def tree1841412279 : Cert := (.cap 7542424695040 [])
private theorem member1841412279 : ExtendsTo22 1841412279 :=
  covers_checked (by decide) tree1841412279 (by decide +kernel)

private def tree1841420471 : Cert := (.cap 7542458249352 [])
private theorem member1841420471 : ExtendsTo22 1841420471 :=
  covers_checked (by decide) tree1841420471 (by decide +kernel)

private def tree1935792695 : Cert := (.cap 7929006879012 [])
private theorem member1935792695 : ExtendsTo22 1935792695 :=
  covers_checked (by decide) tree1935792695 (by decide +kernel)

private def tree1982694327 : Cert := (.cap 8121115963396 [])
private theorem member1982694327 : ExtendsTo22 1982694327 :=
  covers_checked (by decide) tree1982694327 (by decide +kernel)

private def tree1982710631 : Cert := (.cap 8121182744608 [])
private theorem member1982710631 : ExtendsTo22 1982710631 :=
  covers_checked (by decide) tree1982710631 (by decide +kernel)

private def tree1989001655 : Cert := (.cap 8146950778888 [])
private theorem member1989001655 : ExtendsTo22 1989001655 :=
  covers_checked (by decide) tree1989001655 (by decide +kernel)

private def tree1989001691 : Cert := (.cap 8146950926475 [[1,7]])
private theorem member1989001691 : ExtendsTo22 1989001691 :=
  covers_checked (by decide) tree1989001691 (by decide +kernel)

private def tree1989067191 : Cert := (.cap 8147219214353 [])
private theorem member1989067191 : ExtendsTo22 1989067191 :=
  covers_checked (by decide) tree1989067191 (by decide +kernel)

private def tree1989067227 : Cert := (.cap 8147219361799 [])
private theorem member1989067227 : ExtendsTo22 1989067227 :=
  covers_checked (by decide) tree1989067227 (by decide +kernel)

private def tree1989071322 : Cert := (.cap 8147236134915 [])
private theorem member1989071322 : ExtendsTo22 1989071322 :=
  covers_checked (by decide) tree1989071322 (by decide +kernel)

private def tree1992407223 : Cert := (.cap 8160899985736 [])
private theorem member1992407223 : ExtendsTo22 1992407223 :=
  covers_checked (by decide) tree1992407223 (by decide +kernel)

private def tree1992415415 : Cert := (.cap 8160933539912 [])
private theorem member1992415415 : ExtendsTo22 1992415415 :=
  covers_checked (by decide) tree1992415415 (by decide +kernel)

private def tree1992516023 : Cert := (.cap 8161345630784 [])
private theorem member1992516023 : ExtendsTo22 1992516023 :=
  covers_checked (by decide) tree1992516023 (by decide +kernel)

private def tree1994447415 : Cert := (.cap 8169256611905 [])
private theorem member1994447415 : ExtendsTo22 1994447415 :=
  covers_checked (by decide) tree1994447415 (by decide +kernel)

private def tree2396117563 : Cert := (.cap 9814497538048 [])
private theorem member2396117563 : ExtendsTo22 2396117563 :=
  covers_checked (by decide) tree2396117563 (by decide +kernel)

private def tree2915162683 : Cert := (.cap 11940506350736 [])
private theorem member2915162683 : ExtendsTo22 2915162683 :=
  covers_checked (by decide) tree2915162683 (by decide +kernel)

private def tree3014936379 : Cert := (.cap 12349179408419 [])
private theorem member3014936379 : ExtendsTo22 3014936379 :=
  covers_checked (by decide) tree3014936379 (by decide +kernel)

private def tree3055387575 : Cert := (.cap 30107053551621 [])
private theorem member3055387575 : ExtendsTo22 3055387575 :=
  covers_checked (by decide) tree3055387575 (by decide +kernel)

private def tree3070681527 : Cert := (.cap 30169697579521 [])
private theorem member3070681527 : ExtendsTo22 3070681527 :=
  covers_checked (by decide) tree3070681527 (by decide +kernel)

private def tree3070716141 : Cert := (.cap 12577653313601 [])
private theorem member3070716141 : ExtendsTo22 3070716141 :=
  covers_checked (by decide) tree3070716141 (by decide +kernel)

private def tree3071713719 : Cert := (.cap 12581739393541 [])
private theorem member3071713719 : ExtendsTo22 3071713719 :=
  covers_checked (by decide) tree3071713719 (by decide +kernel)

theorem expand000 : Every ExtendsTo22 suffix000 := by
  intro w listed
  simp only [suffix000,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact member767932599
  · exact member994535661
  · exact member1535865198
  · exact member1841412279
  · exact member1841420471
  · exact member1935792695
  · exact member1982694327
  · exact member1982710631
  · exact member1989001655
  · exact member1989001691
  · exact member1989067191
  · exact member1989067227
  · exact member1989071322
  · exact member1992407223
  · exact member1992415415
  · exact member1992516023
  · exact member1994447415
  · exact member2396117563
  · exact member2915162683
  · exact member3014936379
  · exact member3055387575
  · exact member3070681527
  · exact member3070716141
  · exact member3071713719

#print axioms expand000
end Erdos142Interval90.SparseMidpoint.FourSites
