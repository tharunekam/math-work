import AllFiveOriginal
import EndpointReflectionIff

namespace W117Five171Historical
open Green17Bridge W117EndpointReflection

/-- Under the exact left-boundary criterion, the reflected global five cannot all be red. -/
theorem reflected_five (f : Nat → Bool) (hm : counterexampleCNF.eval (reversed f) = true)
    (reds : ∀ i ∈ ([108,75,49,30,17] : List Nat), f i = true) : False := by
  apply W117Five171.globalFive (reversed f) hm
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · change f 108 = true
    exact reds 108 (by decide)
  · change f 75 = true
    exact reds 75 (by decide)
  · change f 49 = true
    exact reds 49 (by decide)
  · change f 30 = true
    exact reds 30 (by decide)
  · change f 17 = true
    exact reds 17 (by decide)

theorem normalized_reflected_five (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (redFirst : f 0 = true) (blueSecond : f 1 = false) (blueThird : f 2 = false)
    (reds : ∀ i ∈ ([108,75,49,30,17] : List Nat), f i = true) : False :=
  reflected_five f (preserves f h redFirst blueSecond blueThird) reds

/-- With the opposite mirror five red and two blue boundary sites, an original model
must contain an explicit red doubled pair at an essential distance. -/
theorem mirrored_five_forces_pair (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (blueSecond : f 1 = false) (blueThird : f 2 = false)
    (reds : ∀ i ∈ ([108,75,49,30,17] : List Nat), f i = true) :
    ∃ d, 3 ≤ d ∧ d ≤ 139 ∧ d ≠ 138 ∧ extended f (2*d) = true ∧ f d = true :=
  doubled_pair_of_failed_reversal f h blueSecond blueThird (fun hm => reflected_five f hm reds)

theorem historical119 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,119] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical120 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,146] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical121 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,155] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical122 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,164] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical123 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,173] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical124 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,182] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical125 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,191] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical126 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,200] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical127 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,227] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical128 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,101] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical129 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,110,77,161] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical130 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,110,77,116] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101,161] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical131 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,110,77,131,56,157,129] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101,161,116] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical132 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,110,77,131,56,157,97] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101,161,116,129] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical133 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,110,77,131,56,157,81,201] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101,161,116,129,97] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical134 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,110,77,131,56,157,81,121,189] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101,161,116,129,97,201] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical135 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,110,77,131,56,157,81,121,187,123] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101,161,116,129,97,201,189] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical136 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,110,77,131,56,157,81,121,187,135] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101,161,116,129,97,201,189,123] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical137 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,110,77,131,56,157,81,121,187,147,174,90,93] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101,161,116,129,97,201,189,123,135] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical138 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,110,77,131,56,157,81,121,187,147,174,90,102] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101,161,116,129,97,201,189,123,135,93] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical139 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,110,77,131,56,157,81,121,187,147,174,90] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101,161,116,129,97,201,189,123,135,93,102] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical140 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,110,77,131,56,157,81,121,187,147,174,93] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101,161,116,129,97,201,189,123,135,90] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical141 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,110,77,131,56,157,81,121,187,147,174] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101,161,116,129,97,201,189,123,135,90,93] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical142 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,110,77,131,56,157,81,121,187,147,149] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101,161,116,129,97,201,189,123,135,174] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical143 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,110,77,131,56,157,81,121,187,147] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101,161,116,129,97,201,189,123,135,174,149] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical144 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,110,77,131,56,157,81,121,187] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101,161,116,129,97,201,189,123,135,147] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical145 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,110,77,131,56,157,81,121,163] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101,161,116,129,97,201,189,187] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical146 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,110,77,131,56,157,81,121] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101,161,116,129,97,201,189,187,163] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical147 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,110,77,131,56,157,81,217] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101,161,116,129,97,201,121] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical148 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,110,77,131,56,157,81] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101,161,116,129,97,201,121,217] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical149 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,110,77,131,56,157,201] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101,161,116,129,97,81] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical150 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,110,77,131,56,157,121] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101,161,116,129,97,81,201] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical151 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,110,77,131,56,157] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101,161,116,129,97,81,201,121] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical152 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,110,77,131,56,159] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101,161,116,157] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical153 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,110,77,131,56,183] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101,161,116,157,159] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical154 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,110,77,131,56,171] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101,161,116,157,159,183] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical155 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,110,77,131,56,181] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101,161,116,157,159,183,171] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical156 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,110,77,131,56,163] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101,161,116,157,159,183,171,181] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical157 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,110,77,131,56,175] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101,161,116,157,159,183,171,181,163] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical158 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,110,77,131,56] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101,161,116,157,159,183,171,181,163,175] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical159 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,110,77,131,68] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101,161,116,56] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical160 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,110,77,131,80] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101,161,116,56,68] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical161 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,110,77,131,188] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101,161,116,56,68,80] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical162 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,110,77,131,176] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101,161,116,56,68,80,188] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical163 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,110,77,131] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101,161,116,56,68,80,188,176] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical164 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,110,77,134] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101,161,116,131] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical165 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,110,77,125] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101,161,116,131,134] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical166 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,110,77,149] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101,161,116,131,134,125] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical167 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,110,77,122] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101,161,116,131,134,125,149] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical168 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,110,77] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101,161,116,131,134,125,149,122] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical169 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,110,167] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101,77] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical170 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,110,107] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101,77,167] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical171 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,110,47] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101,77,167,107] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical172 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,110,32] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101,77,167,107,47] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical173 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,110,122] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101,77,167,107,47,32] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical174 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,110,2] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101,77,167,107,47,32,122] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical175 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254,110] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101,77,167,107,47,32,122,2] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical176 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203,254] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,101,110] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

theorem historical177 (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (hr : ∀ i ∈ ([261,248,229,170,203] : List Nat), f i = true)
    (_hb : ∀ i ∈ ([165,119,146,155,164,173,182,191,200,227,254] : List Nat), f i = false) : False := by
  apply W117Five171.globalFive f h
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hr 170 (by decide)
  · exact hr 203 (by decide)
  · exact hr 229 (by decide)
  · exact hr 248 (by decide)
  · exact hr 261 (by decide)

end W117Five171Historical

#print axioms W117Five171Historical.normalized_reflected_five
#print axioms W117Five171Historical.mirrored_five_forces_pair
#print axioms W117Five171Historical.historical119
#print axioms W117Five171Historical.historical120
#print axioms W117Five171Historical.historical121
#print axioms W117Five171Historical.historical122
#print axioms W117Five171Historical.historical123
#print axioms W117Five171Historical.historical124
#print axioms W117Five171Historical.historical125
#print axioms W117Five171Historical.historical126
#print axioms W117Five171Historical.historical127
#print axioms W117Five171Historical.historical128
#print axioms W117Five171Historical.historical129
#print axioms W117Five171Historical.historical130
#print axioms W117Five171Historical.historical131
#print axioms W117Five171Historical.historical132
#print axioms W117Five171Historical.historical133
#print axioms W117Five171Historical.historical134
#print axioms W117Five171Historical.historical135
#print axioms W117Five171Historical.historical136
#print axioms W117Five171Historical.historical137
#print axioms W117Five171Historical.historical138
#print axioms W117Five171Historical.historical139
#print axioms W117Five171Historical.historical140
#print axioms W117Five171Historical.historical141
#print axioms W117Five171Historical.historical142
#print axioms W117Five171Historical.historical143
#print axioms W117Five171Historical.historical144
#print axioms W117Five171Historical.historical145
#print axioms W117Five171Historical.historical146
#print axioms W117Five171Historical.historical147
#print axioms W117Five171Historical.historical148
#print axioms W117Five171Historical.historical149
#print axioms W117Five171Historical.historical150
#print axioms W117Five171Historical.historical151
#print axioms W117Five171Historical.historical152
#print axioms W117Five171Historical.historical153
#print axioms W117Five171Historical.historical154
#print axioms W117Five171Historical.historical155
#print axioms W117Five171Historical.historical156
#print axioms W117Five171Historical.historical157
#print axioms W117Five171Historical.historical158
#print axioms W117Five171Historical.historical159
#print axioms W117Five171Historical.historical160
#print axioms W117Five171Historical.historical161
#print axioms W117Five171Historical.historical162
#print axioms W117Five171Historical.historical163
#print axioms W117Five171Historical.historical164
#print axioms W117Five171Historical.historical165
#print axioms W117Five171Historical.historical166
#print axioms W117Five171Historical.historical167
#print axioms W117Five171Historical.historical168
#print axioms W117Five171Historical.historical169
#print axioms W117Five171Historical.historical170
#print axioms W117Five171Historical.historical171
#print axioms W117Five171Historical.historical172
#print axioms W117Five171Historical.historical173
#print axioms W117Five171Historical.historical174
#print axioms W117Five171Historical.historical175
#print axioms W117Five171Historical.historical176
#print axioms W117Five171Historical.historical177
