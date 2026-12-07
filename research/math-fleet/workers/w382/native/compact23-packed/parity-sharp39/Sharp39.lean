import EvenFourteen

namespace OMA.Erdos142Sharp39

open OMA.Erdos142Physical.FourTermInterval OMA.Erdos142Even14

set_option maxRecDepth 131072
set_option maxHeartbeats 0

def first : Nat := 956122715792553756349373495
def second : Nat := 956122715792553756349379639

def contact (w : Nat) : Bool := (w == first) || (w == second)

def sameOnBoard (s : Nat → Bool) (w : Nat) : Prop :=
  ∀ i, i < 90 → s i = w.testBit i

def saturated (w : Nat) : Bool :=
  (List.range 90).all (fun i => w.testBit i || !clean 90 (w ||| 2^i))

private theorem determined {s : Nat → Bool} {w : Nat} (free : Free s 90)
    (known : Known s 90 w) (maximal : saturated w = true) : sameOnBoard s w := by
  intro i within
  cases bit : w.testBit i with
  | true => exact (known i bit).2
  | false =>
    apply Bool.eq_false_iff.mpr
    intro chosen
    have allowed := clean_of_known free (extend_known known within chosen)
    have blocked := List.all_eq_true.mp maximal i (List.mem_range.mpr within)
    simp [bit, allowed] at blocked

private theorem clean_sound {w : Nat} (validated : clean 90 w = true) : Free w.testBit 90 := by
  intro a d positive room h₀ h₁ h₂ h₃
  have inside : d ∈ List.range' 1 ((90-1)/3) :=
    List.mem_range'_1.mpr ⟨by omega, by omega⟩
  have zero : aligned w d = 0 :=
    beq_iff_eq.mp (List.all_eq_true.mp validated d inside)
  have atStart := congrArg (fun u : Nat => u.testBit a) zero
  have shift (v j : Nat) : (v >>> j).testBit a = v.testBit (a+j) := by
    simp [Nat.testBit_shiftRight, Nat.add_comm]
  change (aligned w d).testBit a = (0 : Nat).testBit a at atStart
  simp [aligned, Nat.testBit_and, shift, h₀, h₁, h₂, h₃] at atStart

private theorem numbers_agree {s : Nat → Bool} {w : Nat} (same : sameOnBoard s w)
    (start n : Nat) (fit : start+n ≤ 90) : count s start n = count w.testBit start n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    simp only [count, same start (by omega), ih (start+1) (by omega)]

private def checkedBoard (w : Nat) := clean 90 w = true ∧ saturated w = true ∧
  count w.testBit 0 90 = 39 ∧ count w.testBit 0 45 = 23 ∧ count (part w.testBit 0) 0 23 = 14

private theorem first_valid : checkedBoard first := by decide +kernel
private theorem second_valid : checkedBoard second := by decide +kernel

private def accepts (w program : Nat) :=
  evaluate 90 w 16 (List.range' 45 45) contact program = true

private theorem case0 : accepts 23791524792119 0x1050822c14a0af05405e41460ab041826410e09d04982b413e09104b823411e088234829816013904282040fe07d03b81d40e206f03681ac0d206703181840be05d02d := by decide +kernel
private theorem case1 : accepts 23791726364471 0x2089043829411e0900bc822c13a0af04f11a41420950568234162093054829c1060aa390825c14608504081fc0fa07703a81c40de06d03581a40ce06503181840be05d02d := by decide +kernel
private theorem case2 : accepts 23808101451575 0x105482241544ef05782b411e08b04f825414e09105082641344eb0468248aca0870598288c4a08504081fc0fa07703a81c40de06d03581a40ce06503181840be05d02d := by decide +kernel
private theorem case3 : accepts 23808101459255 0x1057824c1284ef055824413208904e82809560a9053827c10e08d04d822c0b608f0568290ac817904282040fe07d03b81d40e206f03681ac0d2067032818c0c205f02e := by decide +kernel
private theorem case4 : accepts 23833871255351 0x104f826414608705913bc12a089045828415208f05582b41360a613a8230c4a091049159414a08504081fc0fa07703a81c40de06d03581a40ce06503181840be05d02d := by decide +kernel
private theorem case5 : accepts 25181681030711 0x410e0a704c82388e20b104a05dc12609a138825c14042f045821412209e40c82bc15208d04e0ac410207f03d81e40de06d03581a40ce06503181840be05d02d := by decide +kernel
private theorem case6 : accepts 25181681032247 0x416209304311c413208f05182541520a704811a412c42f04682282ee0af042206413a09e158828410207f03d81e40de06d03581a40ce06503181840be05d02d := by decide +kernel
private theorem case7 : accepts 25181681038391 0x416208f04311c412608904811a4158332215826413a0a304a82ac116085053829415046a38e825c10207f03d81e40de06d03581a40ce06503181840be05d02d := by decide +kernel
private theorem case8 : accepts 28343593207655 0x821c15e0ab04b82a095608e237825416209b048829c1144e9046824c13208905982809d44a9042820c10207d03981c40de06d03581a40ce06503181840be05d02d := by decide +kernel
private theorem case9 : accepts 28369363011431 0x410e09904682c04ea08a2558254166093054826c12e0882f4828415479d05282741585e0274821410608103e81cc0e206d03581a40ce06503181840be05d02d := by decide +kernel
private theorem case10 : accepts 28369363013063 0x411e09704482bc10c23615982541260ad050823411609d04c8268bd04ea2741e741460a9058821410608103981c40de06d03581a40ce06503181840be05d02d := by decide +kernel
private theorem case11 : accepts 31293373961843 0x822c10e08905582341305242b6824c15a0b2139826c14c16d058825c13e0a304882741405a904282040fe07b03c81d40e606f03681ac0d206703281840be05d02d := by decide +kernel
private theorem case12 : accepts 31731460626035 0x20b3055822c15208705815b411e0a70468260dc209504e826c1220a5051822412609f0561a9410a08103f81ec0f207503981c40de06d03581a40ce06503181840be05d02d := by decide +kernel
private theorem case13 : accepts 31731460627571 0x209104c821c16608b04915b0d46097051829c13e0ad05282341120a9055827412a08f0581a9410a08103f81ec0ee07503981c40de06d03581a40ce06503181840be05d02d := by decide +kernel
private theorem case14 : accepts 32459694611693 0x1054829c15e089058823414852e2968228d4a097051826c13209104f821c12609504e82a85d208303f81ec0f207703a81cc0e206f03681ac0d206503181840be05d02d := by decide +kernel
private theorem case15 : accepts 32466137062637 0x1043828c13208d04710c0a5c6a504482bc13609d052824c1160a9056824414e09f05582501e208303f81ec0f207703a81cc0e206f03681ac0d206503181840be05d02d := by decide +kernel
private theorem case16 : accepts 32491906866413 0x20a70528230a5e087057822411609f055825c11e0950541a9413209b04e824414609305814b410607f03d81e40ee07503981c40de06d03581a40ce06503181840be05d02d := by decide +kernel
private theorem case17 : accepts 32523888385205 0x209704f822c1182e9057821c1305e904d828412608905482c41560ad048828c13a0950520ecc10a08303e81ec0f207703a81cc0e206f03681ac0d206503181840be05d02d := by decide +kernel
private theorem case18 : accepts 32556067182773 0x414a08d051821c1105e9045827c156097047825415a0a904c826c13a09105082c41260ae1d9821410607d03d81e40ee07503981c40de06d03581a40ce06503181840be05d02d := by decide +kernel
private theorem case19 : accepts 32556100638389 0x2095043823c11609d0498220cce09104f826c15a08d059829c1520a305816ac15e0a104c1b8410a08303e81ec0f207503981c40de06d03581a40ce06503181840be05d02d := by decide +kernel
private theorem case20 : accepts 32556100639925 0x415e0b104c822411a08b05982a41385ab043825c14e08f04f828415a094333826c146091049821410607d03d81e40ee07503981c40de06d03581a40ce06503181840be05d02d := by decide +kernel
private theorem case21 : accepts 32557074012341 0x410e0a9047829411208b05882341420af04c825c1205e9056826c13a09f049828c12a0b22d5821410607d03d81e40ee07503981c40de06d03581a40ce06503181840be05d02d := by decide +kernel

private theorem program_for {w : Nat} (listed : w ∈ catalogue) : ∃ code, accepts w code := by
  simp only [catalogue, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst w
    exact ⟨_, case0⟩
  · subst w
    exact ⟨_, case1⟩
  · subst w
    exact ⟨_, case2⟩
  · subst w
    exact ⟨_, case3⟩
  · subst w
    exact ⟨_, case4⟩
  · subst w
    exact ⟨_, case5⟩
  · subst w
    exact ⟨_, case6⟩
  · subst w
    exact ⟨_, case7⟩
  · subst w
    exact ⟨_, case8⟩
  · subst w
    exact ⟨_, case9⟩
  · subst w
    exact ⟨_, case10⟩
  · subst w
    exact ⟨_, case11⟩
  · subst w
    exact ⟨_, case12⟩
  · subst w
    exact ⟨_, case13⟩
  · subst w
    exact ⟨_, case14⟩
  · subst w
    exact ⟨_, case15⟩
  · subst w
    exact ⟨_, case16⟩
  · subst w
    exact ⟨_, case17⟩
  · subst w
    exact ⟨_, case18⟩
  · subst w
    exact ⟨_, case19⟩
  · subst w
    exact ⟨_, case20⟩
  · subst w
    exact ⟨_, case21⟩

private theorem determines_one {s : Nat → Bool} (free : Free s 90)
    (left : count s 0 45 = 23) (even : count (part s 0) 0 23 = 14)
    (large : 39 ≤ count s 0 90) : sameOnBoard s first ∨ sameOnBoard s second := by
  have half : Free s 45 := by
    intro a d pos room
    exact free a d pos (by omega)
  obtain ⟨word, mem, known⟩ := classify_even14 half left even
  obtain ⟨program, checked⟩ := program_for mem
  have initial : Known s 90 word := fun i on => ⟨by have h := (known i on).1; omega, (known i on).2⟩
  have inside (i : Nat) (h : i ∈ List.range' 45 45) : i < 90 := (List.mem_range'_1.mp h).2
  have halves := count_append s 0 45 45
  have enough : 16 ≤ (List.range' 45 45).countP s := by rw [natural_count]; omega
  obtain ⟨v, supported, accepted⟩ := evaluate_sound free initial inside enough checked
  change ((v == first) || (v == second)) = true at accepted
  rcases Bool.or_eq_true.mp accepted with one | two
  · have eq : v = first := beq_iff_eq.mp one
    subst v
    exact Or.inl (determined free supported first_valid.2.1)
  · have eq : v = second := beq_iff_eq.mp two
    subst v
    exact Or.inr (determined free supported second_valid.2.1)

private theorem exact_size {s : Nat → Bool}
    (which : sameOnBoard s first ∨ sameOnBoard s second) : count s 0 90 = 39 := by
  rcases which with one | two
  · exact (numbers_agree one 0 90 (by decide)).trans first_valid.2.2.1
  · exact (numbers_agree two 0 90 (by decide)).trans second_valid.2.2.1

theorem sharp_upper {s : Nat → Bool} (free : Free s 90)
    (left : count s 0 45 = 23) (even : count (part s 0) 0 23 = 14) : count s 0 90 ≤ 39 := by
  by_cases large : 39 ≤ count s 0 90
  · exact (exact_size (determines_one free left even large)).le
  · omega

theorem equality_iff {s : Nat → Bool} (free : Free s 90)
    (left : count s 0 45 = 23) (even : count (part s 0) 0 23 = 14) :
    count s 0 90 = 39 ↔ sameOnBoard s first ∨ sameOnBoard s second :=
  ⟨fun eq => determines_one free left even eq.ge, exact_size⟩

theorem actual_maximizers : first ≠ second ∧
    (∀ w ∈ [first, second], Free w.testBit 90 ∧ count w.testBit 0 90 = 39 ∧
      count w.testBit 0 45 = 23 ∧ count (part w.testBit 0) 0 23 = 14) := by
  refine ⟨by decide, ?_⟩
  intro w member
  have valid : checkedBoard w := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact first_valid
    · exact second_valid
  exact ⟨clean_sound valid.1, valid.2.2⟩

theorem globally_maximal {w : Nat} (member : w ∈ [first, second]) {s : Nat → Bool}
    (free : Free s 90) (contained : Known s 90 w) : sameOnBoard s w := by
  apply determined free contained
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact first_valid.2.1
  · exact second_valid.2.1

#print axioms sharp_upper
#print axioms equality_iff
#print axioms actual_maximizers
#print axioms globally_maximal

end OMA.Erdos142Sharp39
