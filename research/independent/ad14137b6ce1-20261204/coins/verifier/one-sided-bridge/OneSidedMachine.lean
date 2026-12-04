import OneSidedProfile

namespace IndependentCoins489584.OneSided

def seed (m : Bool) : ℕ := if m then 0x88000770008800009 else 0x77000770000900009

theorem seed_valid (m : Bool) : Valid m [true] (seed m) := by
  intro o c r hr hc
  cases m <;> cases o <;> cases c <;> interval_cases r
  all_goals first
    | exfalso; revert hc; decide
    | exact ⟨false,[.pos],.leadingHalf,by decide,by decide⟩
    | exact ⟨true,[.zero],.leadingCarry,by decide,by decide⟩

theorem one_accepted (m : Bool) : Accepts m [true] := by
  cases m <;> exact ⟨false,false,[.pos],.leadingHalf,by decide,by decide⟩

/-- At depth 16 and above the original capacity increments repeat by threes. -/
def phase (d : ℕ) := if d<16 then d else 16+(d-16)%3
def nextPhase (j : ℕ) := if j<18 then j+1 else 16
def increment (j : ℕ) := capacity (j+1)-capacity j

theorem phase_bounds {d : ℕ} (hd : 0<d) : 1≤phase d ∧ phase d≤18 := by
  unfold phase; split <;> omega

theorem phase_step (d : ℕ) : phase (d+1)=nextPhase (phase d) := by
  unfold phase nextPhase
  split_ifs <;> omega

theorem phase_increment {d : ℕ} (hd : 1≤d) :
    capacity (d+1)=capacity d+increment (phase d) := by
  by_cases small : d<16
  · interval_cases d <;> decide
  · have hd' : 16≤d := by omega
    have tail (x : ℕ) (hx : 16≤x) : capacity x=(x-1)/3 := by
      unfold capacity
      split_ifs <;> omega
    have pj : 16≤phase d := by simp [phase,small]
    rw [increment,tail _ (by omega),tail _ hd',tail _ (by omega),tail _ pj]
    simp only [phase,if_neg small]
    omega

/-- Each row packs its 80-bit profile and the two 8-bit successor offsets. -/
def profile (row : ℕ) := row >>> 16
def address (row : ℕ) (b : Bool) := (row >>> (if b then 8 else 0)) % 256

def link (row : ℕ) (next : List ℕ) (b : Bool) (inc : ℕ) : Bool :=
  match next[address row b]? with
  | none => false
  | some following => covers (profile row) (profile following) b inc

def checkRow (row : ℕ) (next : List ℕ) (inc : ℕ) : Bool :=
  acceptsPost (profile row) inc && link row next false inc && link row next true inc

def checkLayer (layer next : List ℕ) (inc : ℕ) : Bool :=
  layer.all fun row => checkRow row next inc

theorem checked_link {row next b inc} (h : link row next b inc=true) :
    ∃ following∈next, covers (profile row) (profile following) b inc=true := by
  unfold link at h
  cases had : next[address row b]? with
  | none => simp [had] at h
  | some z => exact ⟨z,List.mem_of_getElem? had,by simpa [had] using h⟩

structure Book (merged : Bool) where
  layer : ℕ → List ℕ
  initial : ∃ row∈layer 1, profile row=seed merged
  checked : ∀ j : ℕ, 1≤j → j≤18 →
    checkLayer (layer j) (layer (nextPhase j)) (increment j)=true

theorem Book.prefix {m : Bool} (book : Book m) (xs : List Bool) :
    ∃ row∈book.layer (phase (xs.length+1)), Valid m (xs++[true]) (profile row) := by
  induction xs with
  | nil =>
    obtain ⟨row,hrow,eq⟩ := book.initial
    exact ⟨row,hrow,eq.symm ▸ seed_valid m⟩
  | cons b xs ih =>
    obtain ⟨row,mem,v⟩ := ih
    let j := phase (xs.length+1)
    have bounds := phase_bounds (show 0<xs.length+1 by omega)
    have allok := book.checked j bounds.1 bounds.2
    have good := List.all_eq_true.mp allok row mem
    simp only [checkRow,Bool.and_eq_true] at good
    have edge : link row (book.layer (nextPhase j)) b (increment j)=true := by
      cases b
      · exact good.1.2
      · exact good.2
    obtain ⟨dest,memb,dom⟩ := checked_link edge
    have cap : capacity ((xs++[true]).length+1)=capacity (xs++[true]).length+increment j := by
      simpa [j] using phase_increment (d := xs.length+1) (by omega)
    refine ⟨dest,?_,covers_sound v cap dom⟩
    change dest∈book.layer (phase ((xs.length+1)+1))
    rw [phase_step (xs.length+1)]
    exact memb

theorem Book.odd {m : Bool} (book : Book m) (xs : List Bool) :
    Accepts m (true::(xs++[true])) := by
  obtain ⟨row,mem,v⟩ := book.prefix xs
  let j := phase (xs.length+1)
  have bounds := phase_bounds (show 0<xs.length+1 by omega)
  have ok := List.all_eq_true.mp (book.checked j bounds.1 bounds.2) row mem
  simp only [checkRow,Bool.and_eq_true] at ok
  apply acceptsPost_sound v _ ok.1.1
  simpa [j] using phase_increment (d := xs.length+1) (by omega)

end IndependentCoins489584.OneSided

#print axioms IndependentCoins489584.OneSided.Book.odd
