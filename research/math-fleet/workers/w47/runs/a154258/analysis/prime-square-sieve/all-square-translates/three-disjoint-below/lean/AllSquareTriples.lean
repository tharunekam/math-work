import AdjacentEightKernel

namespace A154258.AllSquareTriples

open A154258.AdjacentEight

def fib (k : ℕ) : ℕ := (fibs k).1

private theorem fib_pair (k : ℕ) : fibs k = (Nat.fib k, Nat.fib (k+1)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [fibs, ih]
    change (Nat.fib (k+1), Nat.fib k + Nat.fib (k+1)) = (Nat.fib (k+1), Nat.fib (k+2))
    rw [Nat.fib_add_two]

theorem fib_eq (k : ℕ) : fib k = Nat.fib k := by
  unfold fib
  rw [fib_pair]

def Origin (h i j : ℕ) : Prop :=
  1 < i ∧ 1 < j ∧ (Odd (Nat.fib i) ∨ Odd (Nat.fib j)) ∧ Nat.fib i + (Nat.fib j)^2 = h

def numericOrigin (h i j : ℕ) : Prop :=
  1 < i ∧ 1 < j ∧ (fib i % 2 = 1 ∨ fib j % 2 = 1) ∧ fib i + (fib j)^2 = h

instance (h i j : ℕ) : Decidable (numericOrigin h i j) := by
  unfold numericOrigin
  infer_instance

private theorem convert {h i j : ℕ} (origin : Origin h i j) : numericOrigin h i j := by
  obtain ⟨li,lj,par,eq⟩ := origin
  exact ⟨li,lj,by simpa only [fib_eq] using par.imp Nat.odd_iff.mp Nat.odd_iff.mp,
    by simpa only [fib_eq] using eq⟩

private theorem bounds {h i j : ℕ} (cap : h ≤ 6440000) (origin : Origin h i j) :
    i < 35 ∧ j < 18 := by
  obtain ⟨_,_,_,eq⟩ := origin
  constructor
  · by_contra! bad
    have up : 9227465 ≤ Nat.fib i := Nat.fib_mono bad
    omega
  · by_contra! bad
    have up : 2584 ≤ Nat.fib j := Nat.fib_mono bad
    have sq := Nat.pow_le_pow_left up 2
    omega

def packet (m h : ℕ) (e : Entry) : Prop :=
  1 < e.s ∧ 1 < e.t ∧ e.p % 2 = 1 ∧ (fib e.s % 2 = 1 ∨ fib e.t % 2 = 1) ∧
  e.p + fib e.s + (fib e.t)^2 = m^2 + h ∧ e.p < m^2 ∧
  (∀ j : Fin 18, ¬numericOrigin h e.s j.val) ∧ (∀ i : Fin 35, ¬numericOrigin h i.val e.t)

instance (m h : ℕ) (e : Entry) : Decidable (packet m h e) := by
  unfold packet
  infer_instance

def Certified (m h : ℕ) (e : Entry) : Prop :=
  Nat.Prime e.p ∧ Odd e.p ∧ 1 < e.s ∧ 1 < e.t ∧ (Odd (Nat.fib e.s) ∨ Odd (Nat.fib e.t)) ∧
    e.p + Nat.fib e.s + (Nat.fib e.t)^2 = m^2 + h ∧ e.p < m^2 ∧
    ∀ i j, Origin h i j → e.s ≠ i ∧ e.t ≠ j

theorem certificate {m h : ℕ} {e : Entry} (cap : h ≤ 6440000)
    (prime : e.p.Prime) (checked : packet m h e) : Certified m h e := by
  obtain ⟨si,ti,odd,par,eq,below,forbidS,forbidT⟩ := checked
  refine ⟨prime,Nat.odd_iff.mpr odd,si,ti,?_,?_,below,?_⟩
  · simpa only [fib_eq] using par.imp
      (fun q => Nat.odd_iff.mpr q) (fun q => Nat.odd_iff.mpr q)
  · simpa only [fib_eq] using eq
  · intro i j origin
    obtain ⟨bi,bj⟩ := bounds cap origin
    have ho := convert origin
    constructor
    · intro same
      exact forbidS ⟨j,bj⟩ (same.symm ▸ ho)
    · intro same
      exact forbidT ⟨i,bi⟩ (same.symm ▸ ho)

def ThreeAt (m h : ℕ) : Prop :=
  ∃ es : List Entry, es.length = 3 ∧ (es.map Entry.p).Nodup ∧ (es.map Entry.s).Nodup ∧
    (es.map Entry.t).Nodup ∧ ∀ e ∈ es, Certified m h e

theorem of_triple {m h : ℕ} (x y z : Entry) (cap : h ≤ 6440000)
    (px : x.p.Prime) (py : y.p.Prime) (pz : z.p.Prime)
    (numeric : packet m h x ∧ packet m h y ∧ packet m h z)
    (distinct : ([x,y,z].map Entry.p).Nodup ∧ ([x,y,z].map Entry.s).Nodup ∧
      ([x,y,z].map Entry.t).Nodup) : ThreeAt m h := by
  refine ⟨[x,y,z],rfl,distinct.1,distinct.2.1,distinct.2.2,?_⟩
  intro e mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with a | b | c
  · exact a.symm ▸ certificate cap px numeric.1
  · exact b.symm ▸ certificate cap py numeric.2.1
  · exact c.symm ▸ certificate cap pz numeric.2.2

def AllAt (m : ℕ) : List ℕ → Prop
  | [] => True
  | h :: hs => ThreeAt m h ∧ AllAt m hs

private theorem at_member {m h : ℕ} {hs : List ℕ} (known : AllAt m hs)
    (mem : h ∈ hs) : ThreeAt m h := by
  induction hs with
  | nil => simp at mem
  | cons k ks ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact known.1
    · exact ih known.2 later

def Covers (m : ℕ) (hs : List ℕ) : Prop :=
  ∀ i : Fin 35, ∀ j : Fin 18, let h := fib i.val + (fib j.val)^2
    numericOrigin h i.val j.val → h ≤ 2*m → h ∈ hs

instance (m : ℕ) (hs : List ℕ) : Decidable (Covers m hs) := by unfold Covers; infer_instance

def AllOriginal (m : ℕ) : Prop := ∀ h i j, h ≤ 2*m → Origin h i j → ThreeAt m h

theorem of_table {m : ℕ} (small : 2*m ≤ 6440000) (hs : List ℕ)
    (all : AllAt m hs) (covers : Covers m hs) : AllOriginal m := by
  intro h i j hi origin
  obtain ⟨bi,bj⟩ := bounds (le_trans hi small) origin
  have eq : fib i + (fib j)^2 = h := by simpa only [fib_eq] using origin.2.2.2
  have use := covers ⟨i,bi⟩ ⟨j,bj⟩
  change numericOrigin (fib i + (fib j)^2) i j → fib i + (fib j)^2 ≤ 2*m →
    fib i + (fib j)^2 ∈ hs at use
  rw [eq] at use
  exact at_member all (use (convert origin) hi)

#print axioms certificate
#print axioms of_triple
#print axioms of_table
end A154258.AllSquareTriples
