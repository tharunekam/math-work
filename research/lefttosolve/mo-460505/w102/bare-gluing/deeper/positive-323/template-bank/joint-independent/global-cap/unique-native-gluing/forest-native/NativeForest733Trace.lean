import SignedJoinTrace

-- Checkpoint NativeForest733Part0
namespace W102.NativeForest733.Data
open PlaneTranslateCertificate PlaneTranslateCertificate.SignedJoinTrace
set_option maxRecDepth 8192

def start : List (Fin 2187) := [0, 11, 120]
def signs0 : List (Nat × Nat) := [(11, 254)]
def joins0 : List Step := [⟨11, 0, 11, 254, 243⟩]
def points0 : List (Fin 2187) := [243, 0, 11, 120]
theorem replay0 : replay signs0 joins0 start = some points0 := rfl

end W102.NativeForest733.Data

-- Checkpoint NativeForest733Part1
namespace W102.NativeForest733.Data
open PlaneTranslateCertificate PlaneTranslateCertificate.SignedJoinTrace
set_option maxRecDepth 8192

def signs1 : List (Nat × Nat) := [(120, 607)]
def joins1 : List Step := [⟨120, 0, 120, 607, 487⟩]
def points1 : List (Fin 2187) := [487, 243, 0, 11, 120]
theorem replay1 : replay signs1 joins1 points0 = some points1 := rfl

end W102.NativeForest733.Data

-- Checkpoint NativeForest733Part2
namespace W102.NativeForest733.Data
open PlaneTranslateCertificate PlaneTranslateCertificate.SignedJoinTrace
set_option maxRecDepth 8192

def signs2 : List (Nat × Nat) := [(112, 1129)]
def joins2 : List Step := [⟨120, 11, 112, 1129, 1001⟩]
def points2 : List (Fin 2187) := [1001, 487, 243, 0, 11, 120]
theorem replay2 : replay signs2 joins2 points1 = some points2 := rfl

end W102.NativeForest733.Data

-- Checkpoint NativeForest733Part3
namespace W102.NativeForest733.Data
open PlaneTranslateCertificate PlaneTranslateCertificate.SignedJoinTrace
set_option maxRecDepth 8192

def signs3 : List (Nat × Nat) := [(244, 972)]
def joins3 : List Step := [⟨487, 243, 244, 972, 974⟩]
def points3 : List (Fin 2187) := [974, 1001, 487, 243, 0, 11, 120]
theorem replay3 : replay signs3 joins3 points2 = some points3 := rfl

end W102.NativeForest733.Data

-- Checkpoint NativeForest733Part4
namespace W102.NativeForest733.Data
open PlaneTranslateCertificate PlaneTranslateCertificate.SignedJoinTrace
set_option maxRecDepth 8192

def signs4 : List (Nat × Nat) := [(27, 32)]
def joins4 : List Step := [⟨974, 1001, 27, 32, 976⟩]
def points4 : List (Fin 2187) := [976, 974, 1001, 487, 243, 0, 11, 120]
theorem replay4 : replay signs4 joins4 points3 = some points4 := rfl

end W102.NativeForest733.Data

-- Checkpoint NativeForest733Part5
namespace W102.NativeForest733.Data
open PlaneTranslateCertificate PlaneTranslateCertificate.SignedJoinTrace
set_option maxRecDepth 8192

def signs5 : List (Nat × Nat) := [(733, 0)]
def joins5 : List Step := [⟨976, 243, 733, 0, 1709⟩]
def points5 : List (Fin 2187) := [1709, 976, 974, 1001, 487, 243, 0, 11, 120]
theorem replay5 : replay signs5 joins5 points4 = some points5 := rfl

end W102.NativeForest733.Data

-- Checkpoint NativeForest733Part6
namespace W102.NativeForest733.Data
open PlaneTranslateCertificate PlaneTranslateCertificate.SignedJoinTrace
set_option maxRecDepth 8192

def signs6 : List (Nat × Nat) := [(735, 734)]
def joins6 : List Step := [⟨1709, 974, 735, 734, 979⟩]
def points6 : List (Fin 2187) := [979, 1709, 976, 974, 1001, 487, 243, 0, 11, 120]
theorem replay6 : replay signs6 joins6 points5 = some points6 := rfl

end W102.NativeForest733.Data

-- Checkpoint NativeForest733Part7
namespace W102.NativeForest733.Data
open PlaneTranslateCertificate PlaneTranslateCertificate.SignedJoinTrace
set_option maxRecDepth 8192

def signs7 : List (Nat × Nat) := [(736, 1095)]
def joins7 : List Step := [⟨979, 243, 736, 1095, 605⟩]
def points7 : List (Fin 2187) := [605, 979, 1709, 976, 974, 1001, 487, 243, 0, 11, 120]
theorem replay7 : replay signs7 joins7 points6 = some points7 := rfl

end W102.NativeForest733.Data

-- Checkpoint NativeForest733Part8
namespace W102.NativeForest733.Data
open PlaneTranslateCertificate PlaneTranslateCertificate.SignedJoinTrace
set_option maxRecDepth 8192

def signs8 : List (Nat × Nat) := [(3, 1856)]
def joins8 : List Step := [⟨979, 976, 3, 1856, 639⟩]
def points8 : List (Fin 2187) := [639, 605, 979, 1709, 976, 974, 1001, 487, 243, 0, 11, 120]
theorem replay8 : replay signs8 joins8 points7 = some points8 := rfl

end W102.NativeForest733.Data

-- Checkpoint NativeForest733Part9
namespace W102.NativeForest733.Data
open PlaneTranslateCertificate PlaneTranslateCertificate.SignedJoinTrace
set_option maxRecDepth 8192

def signs9 : List (Nat × Nat) := [(1129, 89)]
def joins9 : List Step := [⟨639, 1709, 1129, 89, 765⟩]
def points9 : List (Fin 2187) := [765, 639, 605, 979, 1709, 976, 974, 1001, 487, 243, 0, 11, 120]
theorem replay9 : replay signs9 joins9 points8 = some points9 := rfl

end W102.NativeForest733.Data

-- Checkpoint NativeForest733Part10
namespace W102.NativeForest733.Data
open PlaneTranslateCertificate PlaneTranslateCertificate.SignedJoinTrace
set_option maxRecDepth 8192

def signs10 : List (Nat × Nat) := [(263, 281)]
def joins10 : List Step := [⟨765, 1001, 263, 281, 783⟩]
def points10 : List (Fin 2187) := [783, 765, 639, 605, 979, 1709, 976, 974, 1001, 487, 243, 0, 11, 120]
theorem replay10 : replay signs10 joins10 points9 = some points10 := rfl

end W102.NativeForest733.Data

-- Checkpoint NativeForest733Part11
namespace W102.NativeForest733.Data
open PlaneTranslateCertificate PlaneTranslateCertificate.SignedJoinTrace
set_option maxRecDepth 8192

def signs11 : List (Nat × Nat) := [(783, 999)]
def joins11 : List Step := [⟨783, 0, 783, 999, 297⟩]
def points11 : List (Fin 2187) := [297, 783, 765, 639, 605, 979, 1709, 976, 974, 1001, 487, 243, 0, 11, 120]
theorem replay11 : replay signs11 joins11 points10 = some points11 := rfl

end W102.NativeForest733.Data

-- Checkpoint NativeForest733Part12
namespace W102.NativeForest733.Data
open PlaneTranslateCertificate PlaneTranslateCertificate.SignedJoinTrace
set_option maxRecDepth 8192

def signs12 : List (Nat × Nat) := [(27, 32)]
def joins12 : List Step := [⟨297, 243, 27, 32, 302⟩]
def points12 : List (Fin 2187) := [302, 297, 783, 765, 639, 605, 979, 1709, 976, 974, 1001, 487, 243, 0, 11, 120]
theorem replay12 : replay signs12 joins12 points11 = some points12 := rfl

end W102.NativeForest733.Data

-- Checkpoint NativeForest733Part13
namespace W102.NativeForest733.Data
open PlaneTranslateCertificate PlaneTranslateCertificate.SignedJoinTrace
set_option maxRecDepth 8192

def signs13 : List (Nat × Nat) := [(785, 765)]
def joins13 : List Step := [⟨297, 1001, 785, 765, 280⟩]
def points13 : List (Fin 2187) := [280, 302, 297, 783, 765, 639, 605, 979, 1709, 976, 974, 1001, 487, 243, 0, 11, 120]
theorem replay13 : replay signs13 joins13 points12 = some points13 := rfl

end W102.NativeForest733.Data

-- Checkpoint NativeForest733Part14
namespace W102.NativeForest733.Data
open PlaneTranslateCertificate PlaneTranslateCertificate.SignedJoinTrace
set_option maxRecDepth 8192

def signs14 : List (Nat × Nat) := [(807, 2108)]
def joins14 : List Step := [⟨280, 979, 807, 2108, 966⟩]
def points14 : List (Fin 2187) := [966, 280, 302, 297, 783, 765, 639, 605, 979, 1709, 976, 974, 1001, 487, 243, 0, 11, 120]
theorem replay14 : replay signs14 joins14 points13 = some points14 := rfl

end W102.NativeForest733.Data

-- Checkpoint NativeForest733Part15
namespace W102.NativeForest733.Data
open PlaneTranslateCertificate PlaneTranslateCertificate.SignedJoinTrace
set_option maxRecDepth 8192

def signs15 : List (Nat × Nat) := [(362, 1095)]
def joins15 : List Step := [⟨280, 639, 362, 1095, 1016⟩]
def points15 : List (Fin 2187) := [1016, 966, 280, 302, 297, 783, 765, 639, 605, 979, 1709, 976, 974, 1001, 487, 243, 0, 11, 120]
theorem replay15 : replay signs15 joins15 points14 = some points15 := rfl

end W102.NativeForest733.Data

-- Checkpoint NativeForest733Part16
namespace W102.NativeForest733.Data
open PlaneTranslateCertificate PlaneTranslateCertificate.SignedJoinTrace
set_option maxRecDepth 8192

def signs16 : List (Nat × Nat) := [(1217, 1055)]
def joins16 : List Step := [⟨280, 765, 1217, 1055, 118⟩]
def points16 : List (Fin 2187) := [118, 1016, 966, 280, 302, 297, 783, 765, 639, 605, 979, 1709, 976, 974, 1001, 487, 243, 0, 11, 120]
theorem replay16 : replay signs16 joins16 points15 = some points16 := rfl

end W102.NativeForest733.Data

-- Checkpoint NativeForest733Part17
namespace W102.NativeForest733.Data
open PlaneTranslateCertificate PlaneTranslateCertificate.SignedJoinTrace
set_option maxRecDepth 8192

def signs17 : List (Nat × Nat) := [(361, 377)]
def joins17 : List Step := [⟨966, 976, 361, 377, 946⟩]
def points17 : List (Fin 2187) := [946, 118, 1016, 966, 280, 302, 297, 783, 765, 639, 605, 979, 1709, 976, 974, 1001, 487, 243, 0, 11, 120]
theorem replay17 : replay signs17 joins17 points16 = some points17 := rfl

end W102.NativeForest733.Data

-- Checkpoint NativeForest733Part18
namespace W102.NativeForest733.Data
open PlaneTranslateCertificate PlaneTranslateCertificate.SignedJoinTrace
set_option maxRecDepth 8192

def signs18 : List (Nat × Nat) := [(15, 255)]
def joins18 : List Step := [⟨1016, 1001, 15, 255, 1250⟩]
def points18 : List (Fin 2187) := [1250, 946, 118, 1016, 966, 280, 302, 297, 783, 765, 639, 605, 979, 1709, 976, 974, 1001, 487, 243, 0, 11, 120]
theorem replay18 : replay signs18 joins18 points17 = some points18 := rfl

end W102.NativeForest733.Data

-- Checkpoint NativeForest733Part19
namespace W102.NativeForest733.Data
open PlaneTranslateCertificate PlaneTranslateCertificate.SignedJoinTrace
set_option maxRecDepth 8192

def signs19 : List (Nat × Nat) := [(251, 327)]
def joins19 : List Step := [⟨1016, 765, 251, 327, 853⟩]
def points19 : List (Fin 2187) := [853, 1250, 946, 118, 1016, 966, 280, 302, 297, 783, 765, 639, 605, 979, 1709, 976, 974, 1001, 487, 243, 0, 11, 120]
theorem replay19 : replay signs19 joins19 points18 = some points19 := rfl

end W102.NativeForest733.Data

-- Checkpoint NativeForest733Part20
namespace W102.NativeForest733.Data
open PlaneTranslateCertificate PlaneTranslateCertificate.SignedJoinTrace
set_option maxRecDepth 8192

def signs20 : List (Nat × Nat) := [(5, 32)]
def joins20 : List Step := [⟨118, 120, 5, 32, 145⟩]
def points20 : List (Fin 2187) := [145, 853, 1250, 946, 118, 1016, 966, 280, 302, 297, 783, 765, 639, 605, 979, 1709, 976, 974, 1001, 487, 243, 0, 11, 120]
theorem replay20 : replay signs20 joins20 points19 = some points20 := rfl

end W102.NativeForest733.Data

-- Checkpoint NativeForest733Part21
namespace W102.NativeForest733.Data
open PlaneTranslateCertificate PlaneTranslateCertificate.SignedJoinTrace
set_option maxRecDepth 8192

def signs21 : List (Nat × Nat) := [(360, 393)]
def joins21 : List Step := [⟨118, 487, 360, 393, 520⟩]
def points21 : List (Fin 2187) := [520, 145, 853, 1250, 946, 118, 1016, 966, 280, 302, 297, 783, 765, 639, 605, 979, 1709, 976, 974, 1001, 487, 243, 0, 11, 120]
theorem replay21 : replay signs21 joins21 points20 = some points21 := rfl

end W102.NativeForest733.Data

-- Checkpoint NativeForest733Part22
namespace W102.NativeForest733.Data
open PlaneTranslateCertificate PlaneTranslateCertificate.SignedJoinTrace
set_option maxRecDepth 8192

def signs22 : List (Nat × Nat) := [(245, 607)]
def joins22 : List Step := [⟨118, 605, 245, 607, 238⟩]
def points22 : List (Fin 2187) := [238, 520, 145, 853, 1250, 946, 118, 1016, 966, 280, 302, 297, 783, 765, 639, 605, 979, 1709, 976, 974, 1001, 487, 243, 0, 11, 120]
theorem replay22 : replay signs22 joins22 points21 = some points22 := rfl

end W102.NativeForest733.Data

-- Checkpoint NativeForest733Part23
namespace W102.NativeForest733.Data
open PlaneTranslateCertificate PlaneTranslateCertificate.SignedJoinTrace
set_option maxRecDepth 8192

def signs23 : List (Nat × Nat) := [(83, 108)]
def joins23 : List Step := [⟨946, 783, 83, 108, 893⟩]
def points23 : List (Fin 2187) := [893, 238, 520, 145, 853, 1250, 946, 118, 1016, 966, 280, 302, 297, 783, 765, 639, 605, 979, 1709, 976, 974, 1001, 487, 243, 0, 11, 120]
theorem replay23 : replay signs23 joins23 points22 = some points23 := rfl

end W102.NativeForest733.Data

-- Checkpoint NativeForest733Part24
namespace W102.NativeForest733.Data
open PlaneTranslateCertificate PlaneTranslateCertificate.SignedJoinTrace
set_option maxRecDepth 8192

def signs24 : List (Nat × Nat) := [(733, 0)]
def joins24 : List Step := [⟨853, 120, 733, 0, 1577⟩]
def points24 : List (Fin 2187) := [1577, 893, 238, 520, 145, 853, 1250, 946, 118, 1016, 966, 280, 302, 297, 783, 765, 639, 605, 979, 1709, 976, 974, 1001, 487, 243, 0, 11, 120]
theorem replay24 : replay signs24 joins24 points23 = some points24 := rfl

end W102.NativeForest733.Data

-- Checkpoint NativeForest733Distinct
namespace W102.NativeForest733.Data
open PlaneTranslateCertificate PlaneTranslateCertificate.SignedJoinTrace
set_option maxRecDepth 8192

theorem distinct28 : points24.Nodup := by decide

end W102.NativeForest733.Data

-- Checkpoint NativeForest733
namespace W102.NativeForest733
open W102.NativeForest733.Data PlaneTranslateCertificate PlaneTranslateCertificate.SignedJoinTrace
set_option maxRecDepth 8192

/-- Under the original signed facts of specimen 323, the orbit labels 112 and 1052
exclude the short direction 733 by a 25-join trace in a single plane. -/
theorem signed112_1129_and_1052_89_exclude_short733 {Plane : Type}
    (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (cover : ∀ a b c : Fin 2187, ∃ P, I.member P a ∧ I.member P b ∧ I.member P c)
    (cap : ∀ (P : Plane) (l : List (Fin 2187)), l.Nodup →
      (∀ a ∈ l, I.member P a) → l.length ≤ 27)
    (h3 : D 3 = 1856)
    (h5 : D 5 = 32)
    (h11 : D 11 = 254)
    (h15 : D 15 = 255)
    (h27 : D 27 = 32)
    (h83 : D 83 = 108)
    (h120 : D 120 = 607)
    (h244 : D 244 = 972)
    (h245 : D 245 = 607)
    (h251 : D 251 = 327)
    (h263 : D 263 = 281)
    (h360 : D 360 = 393)
    (h361 : D 361 = 377)
    (h362 : D 362 = 1095)
    (h735 : D 735 = 734)
    (h736 : D 736 = 1095)
    (h783 : D 783 = 999)
    (h785 : D 785 = 765)
    (h807 : D 807 = 2108)
    (h1217 : D 1217 = 1055)
    (h112 : D 112 = 1129) (h1052 : D 1052 = 89) : D 733 ≠ 0 := by
  intro h733
  obtain ⟨z, col, value⟩ := C.through 0 1052 (by decide)
  have axis : pairAxis (0 : Fin 2187).val (1052 : Fin 2187).val = 1052 := rfl
  rw [axis, h1052] at value
  have third : thirdLabel 89 (0 : Fin 2187).val (1052 : Fin 2187).val = (2061 : Fin 2187).val := rfl
  have hz : z = 2061 := Fin.ext (value.trans third)
  subst z
  have h1129 : D 1129 = 89 := (E.sums 0 1052 2061 col).2.1
  obtain ⟨P, p0, p11, p120⟩ := cover 0 11 120
  have beginPlane : Facts (I.member P) start := ⟨p0, p11, p120, True.intro⟩
  have labels0 : Facts (fun x : Nat × Nat => D x.1 = x.2) signs0 := ⟨h11, True.intro⟩
  have inside0 := replay_sound I D C P signs0 (facts_mem labels0)
    joins0 start points0 (facts_mem beginPlane) replay0
  have labels1 : Facts (fun x : Nat × Nat => D x.1 = x.2) signs1 := ⟨h120, True.intro⟩
  have inside1 := replay_sound I D C P signs1 (facts_mem labels1)
    joins1 points0 points1 inside0 replay1
  have labels2 : Facts (fun x : Nat × Nat => D x.1 = x.2) signs2 := ⟨h112, True.intro⟩
  have inside2 := replay_sound I D C P signs2 (facts_mem labels2)
    joins2 points1 points2 inside1 replay2
  have labels3 : Facts (fun x : Nat × Nat => D x.1 = x.2) signs3 := ⟨h244, True.intro⟩
  have inside3 := replay_sound I D C P signs3 (facts_mem labels3)
    joins3 points2 points3 inside2 replay3
  have labels4 : Facts (fun x : Nat × Nat => D x.1 = x.2) signs4 := ⟨h27, True.intro⟩
  have inside4 := replay_sound I D C P signs4 (facts_mem labels4)
    joins4 points3 points4 inside3 replay4
  have labels5 : Facts (fun x : Nat × Nat => D x.1 = x.2) signs5 := ⟨h733, True.intro⟩
  have inside5 := replay_sound I D C P signs5 (facts_mem labels5)
    joins5 points4 points5 inside4 replay5
  have labels6 : Facts (fun x : Nat × Nat => D x.1 = x.2) signs6 := ⟨h735, True.intro⟩
  have inside6 := replay_sound I D C P signs6 (facts_mem labels6)
    joins6 points5 points6 inside5 replay6
  have labels7 : Facts (fun x : Nat × Nat => D x.1 = x.2) signs7 := ⟨h736, True.intro⟩
  have inside7 := replay_sound I D C P signs7 (facts_mem labels7)
    joins7 points6 points7 inside6 replay7
  have labels8 : Facts (fun x : Nat × Nat => D x.1 = x.2) signs8 := ⟨h3, True.intro⟩
  have inside8 := replay_sound I D C P signs8 (facts_mem labels8)
    joins8 points7 points8 inside7 replay8
  have labels9 : Facts (fun x : Nat × Nat => D x.1 = x.2) signs9 := ⟨h1129, True.intro⟩
  have inside9 := replay_sound I D C P signs9 (facts_mem labels9)
    joins9 points8 points9 inside8 replay9
  have labels10 : Facts (fun x : Nat × Nat => D x.1 = x.2) signs10 := ⟨h263, True.intro⟩
  have inside10 := replay_sound I D C P signs10 (facts_mem labels10)
    joins10 points9 points10 inside9 replay10
  have labels11 : Facts (fun x : Nat × Nat => D x.1 = x.2) signs11 := ⟨h783, True.intro⟩
  have inside11 := replay_sound I D C P signs11 (facts_mem labels11)
    joins11 points10 points11 inside10 replay11
  have labels12 : Facts (fun x : Nat × Nat => D x.1 = x.2) signs12 := ⟨h27, True.intro⟩
  have inside12 := replay_sound I D C P signs12 (facts_mem labels12)
    joins12 points11 points12 inside11 replay12
  have labels13 : Facts (fun x : Nat × Nat => D x.1 = x.2) signs13 := ⟨h785, True.intro⟩
  have inside13 := replay_sound I D C P signs13 (facts_mem labels13)
    joins13 points12 points13 inside12 replay13
  have labels14 : Facts (fun x : Nat × Nat => D x.1 = x.2) signs14 := ⟨h807, True.intro⟩
  have inside14 := replay_sound I D C P signs14 (facts_mem labels14)
    joins14 points13 points14 inside13 replay14
  have labels15 : Facts (fun x : Nat × Nat => D x.1 = x.2) signs15 := ⟨h362, True.intro⟩
  have inside15 := replay_sound I D C P signs15 (facts_mem labels15)
    joins15 points14 points15 inside14 replay15
  have labels16 : Facts (fun x : Nat × Nat => D x.1 = x.2) signs16 := ⟨h1217, True.intro⟩
  have inside16 := replay_sound I D C P signs16 (facts_mem labels16)
    joins16 points15 points16 inside15 replay16
  have labels17 : Facts (fun x : Nat × Nat => D x.1 = x.2) signs17 := ⟨h361, True.intro⟩
  have inside17 := replay_sound I D C P signs17 (facts_mem labels17)
    joins17 points16 points17 inside16 replay17
  have labels18 : Facts (fun x : Nat × Nat => D x.1 = x.2) signs18 := ⟨h15, True.intro⟩
  have inside18 := replay_sound I D C P signs18 (facts_mem labels18)
    joins18 points17 points18 inside17 replay18
  have labels19 : Facts (fun x : Nat × Nat => D x.1 = x.2) signs19 := ⟨h251, True.intro⟩
  have inside19 := replay_sound I D C P signs19 (facts_mem labels19)
    joins19 points18 points19 inside18 replay19
  have labels20 : Facts (fun x : Nat × Nat => D x.1 = x.2) signs20 := ⟨h5, True.intro⟩
  have inside20 := replay_sound I D C P signs20 (facts_mem labels20)
    joins20 points19 points20 inside19 replay20
  have labels21 : Facts (fun x : Nat × Nat => D x.1 = x.2) signs21 := ⟨h360, True.intro⟩
  have inside21 := replay_sound I D C P signs21 (facts_mem labels21)
    joins21 points20 points21 inside20 replay21
  have labels22 : Facts (fun x : Nat × Nat => D x.1 = x.2) signs22 := ⟨h245, True.intro⟩
  have inside22 := replay_sound I D C P signs22 (facts_mem labels22)
    joins22 points21 points22 inside21 replay22
  have labels23 : Facts (fun x : Nat × Nat => D x.1 = x.2) signs23 := ⟨h83, True.intro⟩
  have inside23 := replay_sound I D C P signs23 (facts_mem labels23)
    joins23 points22 points23 inside22 replay23
  have labels24 : Facts (fun x : Nat × Nat => D x.1 = x.2) signs24 := ⟨h733, True.intro⟩
  have inside24 := replay_sound I D C P signs24 (facts_mem labels24)
    joins24 points23 points24 inside23 replay24
  exact (by decide : ¬ (28 ≤ 27)) (cap P points24 distinct28 inside24)

end W102.NativeForest733

#print axioms W102.NativeForest733.signed112_1129_and_1052_89_exclude_short733
