import Std
namespace WFastRup

def clauseMask : List Nat → Nat
  | [] => 0
  | l :: ls => (1 <<< l) ||| clauseMask ls

theorem mem_clauseMask (xs : List Nat) (l : Nat) :
    (clauseMask xs).testBit l = true ↔ l ∈ xs := by
  induction xs with
  | nil => simp [clauseMask]
  | cons v vs ih =>
    simp only [clauseMask, Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

def Compatible (p : Nat → Prop) (mask : Nat) := ∀ l, mask.testBit l = true → ¬ p l
def Satisfied (p : Nat → Prop) (word : Nat) := ∃ l, word.testBit l = true ∧ p l
def AllGood (p : Nat → Prop) (words : List Nat) := ∀ w ∈ words, Satisfied p w

theorem mark_ok {p : Nat → Prop} {m l : Nat} (hm : Compatible p m) (hl : ¬ p l) :
    Compatible p (m ||| (1 <<< l)) := by
  intro j hj
  by_cases e : l = j
  · subst j; exact hl
  · apply hm j
    simpa [Nat.one_shiftLeft, Nat.testBit_two_pow, e] using hj

def freeBits (c m : Nat) := c ^^^ (c &&& m)

theorem live {p : Nat → Prop} {m c l : Nat} (hm : Compatible p m)
    (hl : c.testBit l = true) (hp : p l) : (freeBits c m).testBit l = true := by
  have hf : m.testBit l = false := by
    cases ht : m.testBit l with
    | false => rfl
    | true => exact False.elim (hm l ht hp)
  simp [freeBits, hl, hf]

/-- Recover a candidate singleton index from the powers of two modulo 107 and 47.
The following unit check validates the proposed index before using it. -/
def top (word : Nat) : Nat :=
  let a := (0xd5b116f90960715f2cb270f0c0734ac19ccf260928a6233c5560d0749e9a5b36cd1fcf75e869a7050d2a8552e8ba5a10c77eb4a84fe8987621432a93d324b47ae05363102dd03ef497c5c3b19c8ce8416b07482cc1103571d7828c04000 >>> (7 * (word % 107))) % 128
  let b := (0x24000015101c050000e5825600100040c403415001e36500298400 >>> (5 * (word % 47))) % 32
  a + 106 * ((5 * (b + 23 - (a % 23))) % 23)

inductive Step where
  | hit
  | next (mask : Nat) (todo : List Nat)

def Step.valid (p : Nat → Prop) : Step → Prop
  | .hit => False
  | .next m xs => Compatible p m ∧ AllGood p xs

def pass (opp : Nat → Nat) (m : Nat) (later : List Nat) : List Nat → Step
  | [] => .next m later
  | c :: cs =>
    let remaining := freeBits c m
    if remaining = 0 then .hit else
    if (remaining &&& (remaining-1)) != 0 then pass opp m (c :: later) cs else
    let pivot := top remaining
    if remaining = 1 <<< pivot then pass opp (m ||| (1 <<< opp pivot)) later cs
    else pass opp m (c :: later) cs

theorem pass_sound {p : Nat → Prop} {opp : Nat → Nat} (hop : ∀ l, p l → ¬ p (opp l))
    (cs : List Nat) (m : Nat) (later : List Nat) (hm : Compatible p m)
    (good : AllGood p cs) (old : AllGood p later) :
    (pass opp m later cs).valid p := by
  induction cs generalizing m later with
  | nil => exact ⟨hm,old⟩
  | cons c cs ih =>
    have hcs : AllGood p cs := fun w hw => good w (List.mem_cons_of_mem c hw)
    obtain ⟨l,hl,hp⟩ := good c (List.mem_cons_self ..)
    have seen := live hm hl hp
    dsimp only [pass]
    split
    · rename_i e; rw [e] at seen; simp at seen
    · have skip : (pass opp m (c :: later) cs).valid p := by
        apply ih _ _ hm hcs
        intro w hw; rcases List.mem_cons.mp hw with rfl | hw
        · exact ⟨l,hl,hp⟩
        · exact old _ hw
      split
      · exact skip
      split
      · rename_i e
        have eqn : top (freeBits c m) = l := by
          rw [e, Nat.one_shiftLeft, Nat.testBit_two_pow] at seen
          exact of_decide_eq_true seen
        apply ih _ _ (mark_ok hm (hop _ (eqn.symm ▸ hp))) hcs old
      · exact skip

def loop (opp : Nat → Nat) : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | n+1, m, cs =>
    match pass opp m [] cs with
    | .hit => true
    | .next m' later => if m = m' then false else loop opp n m' later

theorem loop_conflict {p : Nat → Prop} {opp : Nat → Nat} (hop : ∀ l, p l → ¬ p (opp l))
    (fuel m : Nat) (cs : List Nat) (hm : Compatible p m) (good : AllGood p cs)
    (checked : loop opp fuel m cs = true) : False := by
  induction fuel generalizing m cs with
  | zero => simp [loop] at checked
  | succ n ih =>
    have next := pass_sound hop cs m [] hm good (by simp [AllGood])
    cases hv : pass opp m [] cs with
    | hit => rw [hv] at next; exact next
    | next m' cs' =>
      rw [hv] at next
      rcases next with ⟨hm', hg'⟩
      by_cases e : m = m'
      · simp only [loop, hv, if_pos e, Bool.false_eq_true] at checked
      · apply ih m' cs' hm' hg'
        simpa only [loop,hv,if_neg e] using checked

theorem consequence {p : Nat → Prop} {opp : Nat → Nat} (hop : ∀ l, p l → ¬ p (opp l))
    (fuel : Nat) (claim : List Nat) (words : List Nat) (good : AllGood p words)
    (checked : loop opp fuel (clauseMask claim) words = true) : ∃ l ∈ claim, p l := by
  apply Classical.byContradiction; intro h
  apply loop_conflict hop fuel (clauseMask claim) words _ good checked
  intro l hl hp
  exact h ⟨l,(mem_clauseMask claim l).mp hl,hp⟩

def rowCheck (db candidates : Nat → List Nat) (opp : Nat → Nat) (i : Nat) : Bool :=
  let js := candidates i
  loop opp (js.length + 1) (clauseMask (db i)) (js.map fun j => clauseMask (db j))

theorem replay {p : Nat → Prop} {db candidates : Nat → List Nat} {opp : Nat → Nat}
    (hop : ∀ l, p l → ¬ p (opp l)) (earlier : ∀ i j, j ∈ candidates i → j < i)
    (base last : Nat) (inputs : ∀ i, i < base → ∃ l ∈ db i, p l)
    (checks : ∀ i, base ≤ i → i ≤ last → rowCheck db candidates opp i = true) :
    ∀ i, i ≤ last → ∃ l ∈ db i, p l := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases hb : i < base
    · exact inputs i hb
    · have h := checks i (Nat.le_of_not_lt hb) hi
      apply consequence hop _ _ _ _ h
      intro w hw
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
      have lt := earlier i j hj
      obtain ⟨l,hl,hp⟩ := ih j lt (Nat.le_trans (Nat.le_of_lt lt) hi)
      exact ⟨l, (mem_clauseMask _ _).mpr hl, hp⟩

end WFastRup

#print axioms WFastRup.replay
