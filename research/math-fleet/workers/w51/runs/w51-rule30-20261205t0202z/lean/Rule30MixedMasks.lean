import Rule30SixWindow

/-! Finite certificates for every mixture of the two words 10011 and 11011
with at least nine intervening white ticks. Each transition admits both
possible incoming bits. After two blocks every white tick has a determined
first eastern bit. See the sponsor's Rule30StripCertificates, Rule30PaddedWords
and Rule30WhitePaddingMixtures for the method and previous bounds. -/

namespace W51.MixedClock

private def masks : Stage → Bool → List Nat
  | .fresh, false => [0xffffffffffffffff, 0xf7d7f5d77795f5d7, 0xdbebdaeb996adaeb, 0xaa6bba6bab6aba6b, 0x5597759757957517, 0xe7d7e4d66695e4c6, 0xcbea8aaa896a9aaa, 0xaa6ab22aaa6ab22a, 0xa86aa26aa86aa22a, 0xa82aa22aa82a222a, 0xa828a22aa820222a, 0xa028a22aa020222a, 0xa028a02aa020202a, 0x2028202a2020202a, 0x2028202820202028]
  | .fresh, true => [0xffffffffffffffff, 0xf7d7f5d77795f5d7, 0xe7d7e5d76695e5d7, 0xdbebdaab996adaab, 0x5597719757957197, 0xe3d7e5d66695e5c6, 0xdbea9aaa996a9aaa, 0xaa6ab26aaa6ab26a, 0xa86aaa6aa86aaa2a, 0xaa2aa22aaa2a222a, 0xa828a22aa820a22a, 0xa02aa22aa022222a, 0xa828a02aa820202a, 0x2028222a2020222a, 0xa028a028a0202028]
  | .once, false => [0xa028a02aa020202a, 0x1014101510101015, 0x40c140c1804040c1, 0xa090a0b010a0a0b, 0x5516611657006116, 0xa054e4d46494e4c4, 0xcaea0aaa886a0aaa, 0xaa28a22aaa2aa22a, 0xa82aa22aa822a22a, 0xa82aa22aa822222a, 0xa828a22aa820222a, 0xa028a22aa020222a, 0xa028a02aa020202a, 0x2028202a2020202a, 0x2028202820202028]
  | .once, true => [0xa028a02aa020202a, 0x1014101510101015, 0x80c280c2408080c2, 0xa0a0a0a080a0a0a, 0x5514411455004114, 0xa044a4c46084a4c4, 0x8aa20aaa882a0aaa, 0xaa28a22aaa22a22a, 0xa82aa22aa822a22a, 0xa82aa22aa822222a, 0xa828a22aa820222a, 0xa028a22aa020222a, 0xa028a02aa020202a, 0x2028202a2020202a, 0x2028202820202028]
  | .stable, false => [0x2028202820202028, 0x1010101010101010, 0x4040404000404040, 0x808080800080808, 0x1110011011000110, 0xa000a0802080a080, 0x222022200220222, 0xa828a0088820a008, 0x22022220220222, 0xa828a02888202028, 0x2020222220202222, 0xa028a02880202028, 0x2020202220202022, 0x2028202800202028, 0x2020202020202020]
  | .stable, true => [0x2028202820202028, 0x1010101010101010, 0x8080808000808080, 0x202020200020202, 0x4404400444004004, 0x44044440040444, 0x8880088888080888, 0x2220022222020222, 0xa808a0288820a028, 0x2022222220222222, 0xa828a02888202028, 0x2020222220202222, 0xa028a02880202028, 0x2020202220202022, 0x2028202800202028]

private def visible : Bool → Nat
  | false => 0x3ff9
  | true => 0x3fdf

def phase (l : Stage) (m : Bool) (j : ℕ) (v : Window) : Bool :=
  ((masks l m).getD j 0).testBit v.index

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem initial_checked : ∀ (m : Bool) (v : Window), phase .fresh m 0 v = true := by
  decide

theorem initial_admit (m : Bool) (x : Window) : phase .fresh m 0 x = true := initial_checked m x

private theorem tick_checked : ∀ (l : Stage) (m : Bool) (j : Fin 14) (x : Window) (z : Bool),
    phase l m j.val x = true → phase l m (j.val+1) (step (symbol m j.val) z x) = true := by
  intro l
  cases l <;> decide

theorem tick_admit (l : Stage) (m : Bool) (j : ℕ) (hj : j < 14) (x : Window) (z : Bool) :
    phase l m j x = true → phase l m (j+1) (step (symbol m j) z x) = true :=
  tick_checked l m ⟨j,hj⟩ x z

private theorem restart_checked : ∀ (l : Stage) (m m' : Bool) (x : Window),
    phase l m 14 x = true → phase (advance l) m' 0 x = true := by
  intro l
  cases l <;> decide

theorem restart_admit (l : Stage) (m m' : Bool) (x : Window) :
    phase l m 14 x = true → phase (advance l) m' 0 x = true := restart_checked l m m' x

private theorem visible_checked : ∀ (m : Bool) (j : Fin 14) (x : Window),
    phase .stable m j.val x = true → (symbol m j.val || x.one) = (visible m).testBit j.val := by
  decide

theorem stable_masked (m : Bool) (j : ℕ) (hj : j < 14) (x y : Window)
    (hx : phase .stable m j x = true) (hy : phase .stable m j y = true) :
    (symbol m j || x.one) = (symbol m j || y.one) :=
  (visible_checked m ⟨j,hj⟩ x hx).trans (visible_checked m ⟨j,hj⟩ y hy).symm

private theorem idle_checked : ∀ (l : Stage) (m m' : Bool) (x : Window) (z : Bool),
    phase l m 0 x = true → phase l m' 0 (step false z x) = true := by
  intro l
  cases l <;> decide

theorem idle_admit (l : Stage) (m m' : Bool) (x : Window) (z : Bool) :
    phase l m 0 x = true → phase l m' 0 (step false z x) = true := idle_checked l m m' x z

private theorem stable_idle_checked : ∀ (m : Bool) (x : Window),
    phase .stable m 0 x = true → x.one = true := by decide

theorem stable_idle (m : Bool) (x : Window) (hx : phase .stable m 0 x = true) : x.one = true :=
  stable_idle_checked m x hx

end W51.MixedClock
