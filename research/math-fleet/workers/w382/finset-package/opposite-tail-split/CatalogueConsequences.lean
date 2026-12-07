import EndpointLift

namespace W382Interval

/-- Every listed integer is a distinct, labelled 41-point subset of the 91-site interval. -/
def masks91 : List Nat := [
  1771849322771186664384672651,
  1996558497115674436761503035,
  2029079511990021470404095213,
  2133863483880426150262869619,
  2285846444167940015637248183,
  2293238874748987125273835703,
  2293239465044797483979487415,
  2293239492705885644153133623,
  2293239760192702663332313271,
  2293239898608815878830143671,
  2293239898608815878834337975,
  2293239898608815878836435127,
  2293239898608815878837483703,
  2293239907766655253008726199
]

def valid91 (w : Nat) : Bool :=
  checks (Nat.testBit w) 91 && (countOn (Nat.testBit w) 0 91 == 41)

theorem countWitnesses91 : masks91.length = 14 := rfl
theorem distinctWitnesses91 : masks91.Nodup := by decide
theorem validWitnesses91 : masks91.all valid91 = true := by decide

theorem witness91 {z : Nat} (mem : z ∈ masks91) :
    Free (Nat.testBit z) 91 ∧ countOn (Nat.testBit z) 0 91 = 41 := by
  have both := List.all_eq_true.mp validWitnesses91 z mem
  simp [valid91] at both
  exact ⟨freeOfChecks both.1,both.2⟩

theorem noListedExtension : successors (masks91.map Nat.testBit) 91 = [] := by
  have h : (successors (masks91.map Nat.testBit) 91).isEmpty = true := by decide
  cases hlist : successors (masks91.map Nat.testBit) 91 with
  | nil => rfl
  | cons a l => simp [hlist] at h

theorem bound92OfCatalogue (cap91 : ∀ s, Free s 91 → countOn s 0 91 ≤ 41)
    (covers91 : complete (masks91.map Nat.testBit) 91 41) :
    ∀ s, Free s 92 → countOn s 0 92 ≤ 41 :=
  emptySuccCap cap91 covers91 noListedExtension

end W382Interval
