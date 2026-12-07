import ExteriorSearch
import MaskCapacity20Complete

namespace Erdos142Interval90.ExteriorGround
open FourTermInterval FourTermInterval.MaskCapacity.Table20
open Erdos142Interval90.SparseMidpoint (Known clean)
open Erdos142Interval90.ExteriorSearch

def separate (row : Nat × Nat × Nat × Nat) : Bool :=
  let (left, right, req, off) := row
  let combined := left ||| (right <<< 45)
  clean 45 left && clean 45 right &&
    decide (left < 2^45 ∧ right < 2^45 ∧ count left.testBit 0 45 = 21 ∧
      count right.testBit 0 45 = 20 ∧ (combined &&& req) = req ∧ (combined &&& off) = 0)

set_option maxHeartbeats 0
set_option maxRecDepth 131072

/-- Each pair of fixed exterior windows admits the requested populations in the two halves separately. -/
theorem separate_witnesses : ([
  (31804531310647, 32608034490087, 1121883160602375874128019511, 1397504),
  (31804514271415, 32608099571397, 1147295395238318152438153399, 90644348899156943116533576),
  (18610385717431, 32608169825861, 1147297756421559587263350967, 90641692568010328938510152),
  (27406216889015, 32607566894279, 1147275398967742251310154416, 0),
  (27268777673399, 32573777581607, 1146087871371253125215060663, 91852094127150854879411528),
  (31649644315319, 32612262429287, 1147441973066727848531624631, 90498029325164278949444936),
  (27406477984439, 32608168776231, 1147297903995512176955785911, 90641987715915508334034248),
  (31804523151927, 32676252816998, 1149688454453512345150685751, 88213805900004972603506120),
  (31220147585719, 32470729819878, 1142462053143101070587626167, 95477690994374024992226632),
  (22956898943671, 32608135221959, 1147296760297379606953886384, 0),
  (31787351311031, 32608269439687, 1147301482663862476598706871, 90638519728029650898091336),
  (31082977067703, 32608036587238, 1147293181629029307317650103, 90646710082398377972170056)] : List (Nat × Nat × Nat × Nat)).all separate = true := by decide +kernel

theorem excluded0 {s : Nat → Bool} (free : Free s 90)
    (left : count s 0 45 = 21) (right : count s 45 45 = 20)
    (known : Known s 90 1121883160602375874128019511)
    (missing : ∀ i < 90, (1397504 : Nat).testBit i = true → s i = false) : False :=
  refute_masks (InteriorCapacity.of_checked (cap := cap) (reason := reason) checked)
    free left right known missing (by decide +kernel)

theorem excluded1 {s : Nat → Bool} (free : Free s 90)
    (left : count s 0 45 = 21) (right : count s 45 45 = 20)
    (known : Known s 90 1147295395238318152438153399)
    (missing : ∀ i < 90, (90644348899156943116533576 : Nat).testBit i = true → s i = false) : False :=
  refute_masks (InteriorCapacity.of_checked (cap := cap) (reason := reason) checked)
    free left right known missing (by decide +kernel)

theorem excluded2 {s : Nat → Bool} (free : Free s 90)
    (left : count s 0 45 = 21) (right : count s 45 45 = 20)
    (known : Known s 90 1147297756421559587263350967)
    (missing : ∀ i < 90, (90641692568010328938510152 : Nat).testBit i = true → s i = false) : False :=
  refute_masks (InteriorCapacity.of_checked (cap := cap) (reason := reason) checked)
    free left right known missing (by decide +kernel)

theorem excluded3 {s : Nat → Bool} (free : Free s 90)
    (left : count s 0 45 = 21) (right : count s 45 45 = 20)
    (known : Known s 90 1147275398967742251310154416)
    (missing : ∀ i < 90, (0 : Nat).testBit i = true → s i = false) : False :=
  refute_masks (InteriorCapacity.of_checked (cap := cap) (reason := reason) checked)
    free left right known missing (by decide +kernel)

theorem excluded4 {s : Nat → Bool} (free : Free s 90)
    (left : count s 0 45 = 21) (right : count s 45 45 = 20)
    (known : Known s 90 1146087871371253125215060663)
    (missing : ∀ i < 90, (91852094127150854879411528 : Nat).testBit i = true → s i = false) : False :=
  refute_masks (InteriorCapacity.of_checked (cap := cap) (reason := reason) checked)
    free left right known missing (by decide +kernel)

theorem excluded5 {s : Nat → Bool} (free : Free s 90)
    (left : count s 0 45 = 21) (right : count s 45 45 = 20)
    (known : Known s 90 1147441973066727848531624631)
    (missing : ∀ i < 90, (90498029325164278949444936 : Nat).testBit i = true → s i = false) : False :=
  refute_masks (InteriorCapacity.of_checked (cap := cap) (reason := reason) checked)
    free left right known missing (by decide +kernel)

theorem excluded6 {s : Nat → Bool} (free : Free s 90)
    (left : count s 0 45 = 21) (right : count s 45 45 = 20)
    (known : Known s 90 1147297903995512176955785911)
    (missing : ∀ i < 90, (90641987715915508334034248 : Nat).testBit i = true → s i = false) : False :=
  refute_masks (InteriorCapacity.of_checked (cap := cap) (reason := reason) checked)
    free left right known missing (by decide +kernel)

theorem excluded7 {s : Nat → Bool} (free : Free s 90)
    (left : count s 0 45 = 21) (right : count s 45 45 = 20)
    (known : Known s 90 1149688454453512345150685751)
    (missing : ∀ i < 90, (88213805900004972603506120 : Nat).testBit i = true → s i = false) : False :=
  refute_masks (InteriorCapacity.of_checked (cap := cap) (reason := reason) checked)
    free left right known missing (by decide +kernel)

theorem excluded8 {s : Nat → Bool} (free : Free s 90)
    (left : count s 0 45 = 21) (right : count s 45 45 = 20)
    (known : Known s 90 1142462053143101070587626167)
    (missing : ∀ i < 90, (95477690994374024992226632 : Nat).testBit i = true → s i = false) : False :=
  refute_masks (InteriorCapacity.of_checked (cap := cap) (reason := reason) checked)
    free left right known missing (by decide +kernel)

theorem excluded9 {s : Nat → Bool} (free : Free s 90)
    (left : count s 0 45 = 21) (right : count s 45 45 = 20)
    (known : Known s 90 1147296760297379606953886384)
    (missing : ∀ i < 90, (0 : Nat).testBit i = true → s i = false) : False :=
  refute_masks (InteriorCapacity.of_checked (cap := cap) (reason := reason) checked)
    free left right known missing (by decide +kernel)

theorem excluded10 {s : Nat → Bool} (free : Free s 90)
    (left : count s 0 45 = 21) (right : count s 45 45 = 20)
    (known : Known s 90 1147301482663862476598706871)
    (missing : ∀ i < 90, (90638519728029650898091336 : Nat).testBit i = true → s i = false) : False :=
  refute_masks (InteriorCapacity.of_checked (cap := cap) (reason := reason) checked)
    free left right known missing (by decide +kernel)

theorem excluded11 {s : Nat → Bool} (free : Free s 90)
    (left : count s 0 45 = 21) (right : count s 45 45 = 20)
    (known : Known s 90 1147293181629029307317650103)
    (missing : ∀ i < 90, (90646710082398377972170056 : Nat).testBit i = true → s i = false) : False :=
  refute_masks (InteriorCapacity.of_checked (cap := cap) (reason := reason) checked)
    free left right known missing (by decide +kernel)

theorem positive_core3 {s : Nat → Bool} (free : Free s 90)
    (left : count s 0 45 = 21) (right : count s 45 45 = 20)
    (known : Known s 90 1147275398967742251310154416) : False :=
  excluded3 free left right known (by simp)

theorem positive_core9 {s : Nat → Bool} (free : Free s 90)
    (left : count s 0 45 = 21) (right : count s 45 45 = 20)
    (known : Known s 90 1147296760297379606953886384) : False :=
  excluded9 free left right known (by simp)

end Erdos142Interval90.ExteriorGround
