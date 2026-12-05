import GeometrySound
import LexClauses

namespace W386LexModel
open W386Resolution W386Geometry W386Symmetry W386LexClauses W40Coloring W40Rules W40Atoms

def model (p : Nat → Bool) (xs ys : List Bool) (j : Nat) : Prop :=
  if j < 1040 then p j = true else eqPrefix xs ys (j-1039) = true

def gate : Nat → List Nat
  | 0 => []
  | m+1 => [2*(1040+m)]

def row (n a b t : Nat) : List Nat := gate n ++ match t with
  | 0 => [2*a,2*b+1]
  | 1 => [2*a+1,2*b+1,2*(1040+n)+1]
  | _ => [2*a,2*b,2*(1040+n)+1]

theorem sat_pos {v : Nat → Prop} {r : List Nat} (i : Nat)
    (mem : 2*i+1 ∈ r) (hv : v i) : Sat v (maskOf r) := by
  apply sat_of_literal mem
  exact Or.inl ⟨by omega, by rwa [show (2*i+1)/2 = i by omega]⟩

theorem sat_neg {v : Nat → Prop} {r : List Nat} (i : Nat)
    (mem : 2*i ∈ r) (hv : ¬ v i) : Sat v (maskOf r) := by
  apply sat_of_literal mem
  exact Or.inr ⟨by omega,by simpa using hv⟩

theorem gate_sat {p : Nat → Bool} {xs ys : List Bool} {n : Nat}
    (bad : eqPrefix xs ys n = false) (tail : List Nat) :
    Sat (model p xs ys) (maskOf (gate n ++ tail)) := by
  cases n with
  | zero => simp [eqPrefix] at bad
  | succ m =>
    apply sat_neg (1040+m) (by simp [gate])
    have hi : ¬ 1040+m < 1040 := by omega
    have ix : 1040+m-1039 = m+1 := by omega
    simp [model,hi,ix,bad]

theorem row_sat (p : Nat → Bool) (xs ys : List Bool) (n a b t : Nat)
    (bound : n<xs.length) (len : xs.length=ys.length)
    (lex : LexOK xs ys=true)
    (ha : a<1040) (hb : b<1040)
    (ax : p a = bit xs n) (by' : p b = bit ys n) :
    Sat (model p xs ys) (maskOf (row n a b t)) := by
  have xp : bit xs n = true → model p xs ys a := by simp [model,ha,ax]
  have xn : bit xs n = false → ¬ model p xs ys a := by simp [model,ha,ax]
  have yp : bit ys n = true → model p xs ys b := by simp [model,hb,by']
  have yn : bit ys n = false → ¬ model p xs ys b := by simp [model,hb,by']
  have zp : eqPrefix xs ys (n+1) = true → model p xs ys (1040+n) := by
    have hi : ¬ 1040+n<1040 := by omega
    have ix : 1040+n-1039=n+1 := by omega
    simp [model,hi,ix]
  obtain ⟨order,t1,t2⟩ := clauses xs ys n bound len lex
  cases t with
  | zero =>
    rcases order with bad | x | y
    · exact gate_sat bad _
    · exact sat_neg a (by simp [row]) (xn x)
    · exact sat_pos b (by simp [row]) (yp y)
  | succ t =>
    cases t with
    | zero =>
      rcases t1 with bad | x | y | z
      · exact gate_sat bad _
      · exact sat_pos a (by simp [row]) (xp x)
      · exact sat_pos b (by simp [row]) (yp y)
      · exact sat_pos _ (by simp [row]) (zp z)
    | succ _ =>
      rcases t2 with bad | x | y | z
      · exact gate_sat bad _
      · exact sat_neg a (by simp [row]) (xn x)
      · exact sat_neg b (by simp [row]) (yn y)
      · exact sat_pos _ (by simp [row]) (zp z)

theorem bit_map {α : Type} (f : α → Bool) (ps : List α) (n : Nat) (q : α)
    (hp : ps[n]? = some q) : bit (ps.map f) n = f q := by
  induction ps generalizing n with
  | nil => simp at hp
  | cons x xs ih =>
    cases n with
    | zero => simpa [bit] using congrArg f (show x=q by simpa using hp)
    | succ k => exact ih k (by simpa using hp)

theorem length_at {α : Type} (xs : List α) (i : Nat) (a : α) (e : xs[i]? = some a) : i < xs.length := by
  induction xs generalizing i with
  | nil => simp at e
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ j => exact Nat.succ_lt_succ (ih j (by simpa using e))

def mirrored (q : Fin 16 × Fin 16 × Fin 16) := (flip q.2.2,flip q.2.1,flip q.1)

theorem lexical (atom : Nat → Atom) (k : Coloring) (ps : List (Fin 16 × Fin 16 × Fin 16))
    (lex : LexOK (readings k ps) (readings (reflect k) ps) = true)
    (n a b t : Nat) (q : Fin 16 × Fin 16 × Fin 16) (atq : ps[n]? = some q)
    (ha : a<1040) (hb : b<1040) (ca : atom a = .inl q) (cb : atom b = .inl (mirrored q)) :
    Sat (model (fun j => atomValue k (atom j)) (readings k ps) (readings (reflect k) ps))
      (maskOf (row n a b t)) := by
  apply row_sat
  · change n < (List.map _ ps).length
    rw [List.length_map]
    exact length_at ps n q atq
  · simp [readings]
  · exact lex
  · exact ha
  · exact hb
  · rw [ca]
    exact (bit_map (fun z => k z.1 z.2.1 z.2.2) ps n q atq).symm
  · rw [cb]
    exact (bit_map (fun z => reflect k z.1 z.2.1 z.2.2) ps n q atq).symm
end W386LexModel
#print axioms W386LexModel.lexical
