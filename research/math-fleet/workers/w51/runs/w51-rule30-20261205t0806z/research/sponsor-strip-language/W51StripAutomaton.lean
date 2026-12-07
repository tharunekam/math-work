import Init

/-! A deterministic six-cell observer. Each row records a set of eastern
strips, its two successor states, and an integer weight for counting words.
State 120 is the rejecting state. The physical interpretation is proved in
the companion module. -/
set_option maxRecDepth 100000

namespace W51.StripAutomaton

abbrev State := Fin 121

structure Node where
  mask : Nat
  white : State
  black : State
  weight : Nat

def nodes : Array Node := #[
  ⟨0x4444444444044444, 1, 0, 140⟩,
  ⟨0x8888088888080888, 2, 3, 70⟩,
  ⟨0x2222022222220222, 4, 5, 72⟩,
  ⟨0x1111111111111111, 6, 7, 33⟩,
  ⟨0xa828a0288820a028, 8, 3, 98⟩,
  ⟨0x5414501444105014, 9, 10, 10⟩,
  ⟨0x5555515555515155, 11, 12, 8⟩,
  ⟨0xa282a0822280a082, 13, 14, 42⟩,
  ⟨0x2022222220222222, 15, 16, 114⟩,
  ⟨0xc8c848c8884848c8, 120, 17, 6⟩,
  ⟨0x84c684c6428484c6, 120, 18, 10⟩,
  ⟨0xd9c958c9994858c9, 120, 19, 3⟩,
  ⟨0xe6c6a4c66684a4c6, 120, 14, 10⟩,
  ⟨0x22a822a0822822a, 20, 6, 48⟩,
  ⟨0x4555455544154555, 11, 21, 15⟩,
  ⟨0xa828a02888202028, 22, 23, 158⟩,
  ⟨0x5414501454101014, 24, 10, 13⟩,
  ⟨0x5515551555151515, 19, 12, 10⟩,
  ⟨0x4545454545454545, 11, 25, 16⟩,
  ⟨0xddd77ddf9bc57ddf, 120, 26, 5⟩,
  ⟨0xa82aa22aa822a228, 27, 17, 65⟩,
  ⟨0xe6c6e4466684e446, 120, 28, 20⟩,
  ⟨0x2028222a2020222a, 29, 16, 201⟩,
  ⟨0x1010111110101111, 30, 31, 36⟩,
  ⟨0xe4c2eccae4c0ecca, 120, 32, 10⟩,
  ⟨0x6646644666046446, 120, 33, 21⟩,
  ⟨0xefd7edd7efd5edd7, 120, 34, 8⟩,
  ⟨0xa82aa222a8222222, 35, 17, 88⟩,
  ⟨0x4455445544154455, 36, 37, 30⟩,
  ⟨0xa028a028a0202028, 38, 39, 289⟩,
  ⟨0x5041504110404041, 36, 10, 8⟩,
  ⟨0xa082a08220808082, 40, 32, 46⟩,
  ⟨0x515051505150515, 19, 21, 16⟩,
  ⟨0x4454445444144454, 9, 37, 32⟩,
  ⟨0xe7d7e5576795e557, 120, 41, 12⟩,
  ⟨0xa828a22aa820222a, 42, 17, 122⟩,
  ⟨0xc9c948c9894858c9, 120, 43, 3⟩,
  ⟨0xc6c6c4464684c446, 120, 44, 42⟩,
  ⟨0x2028202a2020202a, 45, 46, 360⟩,
  ⟨0x1010101110101011, 44, 47, 74⟩,
  ⟨0x20a022a0802022a, 48, 6, 54⟩,
  ⟨0xe6d7e4576695e457, 120, 49, 18⟩,
  ⟨0xa028a22aa020222a, 50, 51, 173⟩,
  ⟨0x55d7755f13c5655f, 120, 52, 5⟩,
  ⟨0x4445444544454445, 36, 53, 64⟩,
  ⟨0x2028202820202028, 45, 54, 526⟩,
  ⟨0x1414141414141414, 55, 55, 14⟩,
  ⟨0x8082808200808082, 40, 56, 47⟩,
  ⟨0xa828a228a800a228, 57, 58, 74⟩,
  ⟨0xc6d7c4574695c457, 120, 59, 27⟩,
  ⟨0xa028a02aa020202a, 38, 60, 248⟩,
  ⟨0x5414501554101015, 61, 10, 12⟩,
  ⟨0xe657e4d66695e4d6, 120, 62, 8⟩,
  ⟨0x4646444646044446, 120, 0, 93⟩,
  ⟨0x1010101010101010, 63, 64, 264⟩,
  ⟨0xccc2ccc2ccc0ccc2, 120, 56, 11⟩,
  ⟨0x505050505050505, 19, 25, 17⟩,
  ⟨0xa022a222a0222222, 65, 51, 101⟩,
  ⟨0x5011511150111111, 43, 12, 10⟩,
  ⟨0xc6c7c4474685c447, 120, 66, 41⟩,
  ⟨0x1014101510101015, 67, 55, 13⟩,
  ⟨0x40c148c9804048c9, 120, 68, 8⟩,
  ⟨0xc7d5c5554695c555, 120, 69, 12⟩,
  ⟨0x4440444044404440, 70, 71, 238⟩,
  ⟨0x8880888088808880, 72, 73, 158⟩,
  ⟨0xa828a02a8820202a, 22, 74, 140⟩,
  ⟨0x4647444746054447, 120, 53, 62⟩,
  ⟨0x40c140c1804040c1, 120, 75, 9⟩,
  ⟨0x516051703050517, 120, 21, 13⟩,
  ⟨0xe6c7e4476685e447, 120, 76, 18⟩,
  ⟨0x808080808080808, 77, 78, 93⟩,
  ⟨0x404040404040404, 64, 63, 264⟩,
  ⟨0x202020202020202, 4, 0, 158⟩,
  ⟨0x101010101010101, 79, 80, 79⟩,
  ⟨0x1514151511141515, 19, 24, 10⟩,
  ⟨0x506050702050507, 120, 25, 14⟩,
  ⟨0x4657445746154457, 120, 37, 28⟩,
  ⟨0x2220022022000220, 81, 82, 81⟩,
  ⟨0x1110111011101110, 83, 84, 59⟩,
  ⟨0x1101100111001001, 85, 7, 33⟩,
  ⟨0x2202200222002002, 86, 33, 86⟩,
  ⟨0xa000a0208020a020, 87, 88, 110⟩,
  ⟨0x5000501040105010, 89, 10, 12⟩,
  ⟨0x5040504010405040, 90, 91, 10⟩,
  ⟨0xa080a0802080a080, 2, 92, 79⟩,
  ⟨0x41104101401041, 11, 93, 8⟩,
  ⟨0x28802808208028, 94, 3, 98⟩,
  ⟨0x2022202200222022, 95, 46, 128⟩,
  ⟨0x1011101100111011, 18, 96, 38⟩,
  ⟨0x4048404800484048, 120, 46, 9⟩,
  ⟨0x4848484808484848, 120, 74, 6⟩,
  ⟨0x484048400840484, 120, 97, 10⟩,
  ⟨0x111011100110111, 6, 98, 47⟩,
  ⟨0x486248202842402, 120, 99, 10⟩,
  ⟨0x2022222220222220, 15, 100, 114⟩,
  ⟨0x2828202808202028, 101, 78, 178⟩,
  ⟨0x8282808202808082, 13, 18, 42⟩,
  ⟨0x4541054044010540, 11, 102, 16⟩,
  ⟨0xa282a0022280a002, 103, 28, 63⟩,
  ⟨0x4515441444114404, 36, 21, 15⟩,
  ⟨0x5414501044101010, 104, 10, 14⟩,
  ⟨0x2020222020202220, 29, 105, 208⟩,
  ⟨0x2600240426042404, 120, 106, 21⟩,
  ⟨0x2a802a0822802a, 107, 17, 65⟩,
  ⟨0x4040484880404848, 120, 108, 12⟩,
  ⟨0x5010501040101010, 109, 10, 23⟩,
  ⟨0x4450445044104450, 90, 37, 32⟩,
  ⟨0x282a222a28222228, 110, 17, 88⟩,
  ⟨0x514051501040415, 19, 111, 18⟩,
  ⟨0x4040404800404048, 120, 112, 25⟩,
  ⟨0xa828a220a8202220, 42, 58, 122⟩,
  ⟨0xc442a4424480a442, 120, 113, 22⟩,
  ⟨0x414041400040414, 55, 114, 38⟩,
  ⟨0x415041504150405, 26, 37, 33⟩,
  ⟨0xc440844044808440, 120, 115, 46⟩,
  ⟨0x401040504050405, 26, 116, 70⟩,
  ⟨0x4642044246000442, 120, 117, 97⟩,
  ⟨0x404440404044404, 118, 0, 146⟩,
  ⟨0x8888088888080880, 119, 3, 79⟩,
  ⟨0x2220020222020202, 4, 33, 86⟩,
  ⟨0x0, 120, 120, 0⟩]

def node (s : State) : Node := nodes[s.val]?.getD ⟨0,120,120,0⟩
def dead : State := 120
def jump (s : State) (a : Bool) : State := if a then (node s).black else (node s).white

def words : Nat → State → List (List Bool)
  | 0, s => if s=dead then [] else [[]]
  | n+1, s => ((words n (jump s false)).map (false :: ·)) ++ ((words n (jump s true)).map (true :: ·))

def accepts : State → List Bool → Bool
  | s, [] => decide (s≠dead)
  | s, a :: v => decide (jump s a≠dead) && accepts (jump s a) v

theorem dead_words (n : Nat) : words n dead=[] := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    have z : jump dead false=dead := by decide +kernel
    have o : jump dead true=dead := by decide +kernel
    simp [words,z,o,ih]

private theorem live_of_mem {n : Nat} {s : State} {v : List Bool} (mem : v∈words n s) : s≠dead := by
  intro eq
  rw [eq,dead_words] at mem
  contradiction

theorem words_spec (n : Nat) (s : State) {v : List Bool} (mem : v∈words n s) :
    v.length=n ∧ accepts s v=true := by
  induction n generalizing s v with
  | zero =>
    have live := live_of_mem mem
    have e : v=[] := by simpa [words,live] using mem
    subst v
    simp [accepts,live]
  | succ n ih =>
    rcases List.mem_append.mp mem with z | o
    · obtain ⟨u,h,rfl⟩ := List.mem_map.mp z
      obtain ⟨len,good⟩ := ih _ h
      simp [accepts,live_of_mem h,good,len]
    · obtain ⟨u,h,rfl⟩ := List.mem_map.mp o
      obtain ⟨len,good⟩ := ih _ h
      simp [accepts,live_of_mem h,good,len]

private theorem tag_nodup (a : Bool) {xs : List (List Bool)} (h : xs.Nodup) :
    (xs.map (a :: ·)).Nodup := by
  apply List.pairwise_map.mpr
  exact h.imp (fun ne eq => ne (List.cons.inj eq).2)

theorem words_nodup (n : Nat) (s : State) : (words n s).Nodup := by
  induction n generalizing s with
  | zero => simp only [words]; split <;> simp
  | succ n ih =>
    apply List.nodup_append.mpr
    refine ⟨tag_nodup _ (ih _),tag_nodup _ (ih _),?_⟩
    intro u hu v hv
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv
    simp

private theorem base_weights : ∀ s : State,
    (node s).weight≤526*(words 0 s).length := by decide +kernel

private theorem step_weights : ∀ s : State, 3*(node s).weight≤
    2*((node (jump s false)).weight+(node (jump s true)).weight) := by decide +kernel

theorem weight_bound (n : Nat) (s : State) :
    3^n*(node s).weight≤2^n*(526*(words n s).length) := by
  induction n generalizing s with
  | zero => simpa using base_weights s
  | succ n ih =>
    let l := jump s false
    let r := jump s true
    calc
      3^(n+1)*(node s).weight = 3^n*(3*(node s).weight) := by rw [Nat.pow_succ,Nat.mul_assoc]
      _ ≤ 3^n*(2*((node l).weight+(node r).weight)) := Nat.mul_le_mul_left _ (step_weights s)
      _ = 2*(3^n*(node l).weight+3^n*(node r).weight) := by rw [Nat.mul_left_comm, Nat.mul_add]
      _ ≤ 2*(2^n*(526*(words n l).length)+2^n*(526*(words n r).length)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add (ih l) (ih r))
      _ = 2^(n+1)*(526*(words (n+1) s).length) := by
        simp only [words,List.length_append,List.length_map,Nat.pow_succ,Nat.mul_add,l,r]
        ac_rfl

/-- At least (3/2)^n / 4 pairwise distinct words of every length are accepted. -/
theorem many_words (n : Nat) : 3^n≤4*(2^n*(words n 0).length) := by
  have h := weight_bound n 0
  have entry : (node 0).weight=140 := by decide +kernel
  rw [entry,Nat.mul_left_comm (2^n) 526] at h
  omega

#print axioms words_spec
#print axioms words_nodup
#print axioms weight_bound
#print axioms many_words
end W51.StripAutomaton
