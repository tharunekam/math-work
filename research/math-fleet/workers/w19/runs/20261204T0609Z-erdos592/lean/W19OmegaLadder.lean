/- SPDX-License-Identifier: Apache-2.0
The standard omega ladder has singleton intervals. Selected finite heights
can be moved to arbitrary increasing finite levels by inserting unary nodes.
The incoming LCA tag at every physical leaf follows the same level map.
-/
import W19OmegaTrace
namespace W19OmegaLadder
open W19OmegaRows W19OmegaTrace Erdos591Proof
noncomputable section

def mapTuple {X Y : Type} (f : X → Y) : (k : ℕ) → Tuple X k → Tuple Y k
  | 0,_ => PUnit.unit
  | k+1,t => toLex (f (ofLex t).1,mapTuple f k (ofLex t).2)

theorem mapTuple_mono {X Y : Type} [LinearOrder X] [LinearOrder Y]
    (f : X → Y) (hf : StrictMono f) (k : ℕ) : StrictMono (mapTuple f k) := by
  induction k with
  | zero => exact fun _ _ h => (lt_irrefl _ h).elim
  | succ k ih =>
    rintro ⟨x,xs⟩ ⟨y,ys⟩ h
    rcases Prod.Lex.lt_iff.mp h with h|⟨h,ht⟩
    · exact Prod.Lex.lt_iff.mpr (Or.inl (hf h))
    · change x=y at h
      subst y
      exact Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl,ih ht⟩)

def one {n : ℕ} (x : Nest ℕ n) : Nest ℕ (n+1) := ⟨1,toLex (x,PUnit.unit)⟩

inductive Lift : ℕ → ℕ → Type
  | atom : Lift 0 0
  | unary {n m} : Lift n m → Lift n (m+1)
  | branch {n m} : Lift n m → Lift (n+1) (m+1)

def Lift.realize : {n m : ℕ} → Lift n m → Nest ℕ n → Nest ℕ m
  | _,_,.atom,x => x
  | _,_,.unary p,x => one (p.realize x)
  | _,_,.branch p,w => ⟨w.len,mapTuple p.realize w.len w.letters⟩

theorem Lift.mono {n m : ℕ} (p : Lift n m) : StrictMono p.realize := by
  induction p with
  | atom => exact strictMono_id
  | unary p ih =>
    intro x y h
    exact (Word.lt_iff _ _).mpr (Or.inr ⟨rfl,Prod.Lex.lt_iff.mpr (Or.inl (ih h))⟩)
  | branch p ih =>
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    rcases (Word.lt_iff _ _).mp h with h|⟨h,ht⟩
    · exact (Word.lt_iff _ _).mpr (Or.inl h)
    · change i=j at h
      subst j
      exact (Word.lt_iff _ _).mpr (Or.inr ⟨rfl,mapTuple_mono _ ih _ ht⟩)

def Lift.Moves (f : ℕ → ℕ) : {n m : ℕ} → Lift n m → Prop
  | _,_,.atom => True
  | _,_,.unary p => p.Moves f
  | n+1,m+1,.branch p => p.Moves f ∧ f (n+1)=m+1

theorem top_pad {n m : ℕ} (p : Lift n m) (f : ℕ → ℕ) (hp : p.Moves f)
    (t : ℕ) (ht : m≤t) : ∃ q : Lift n t, q.Moves f := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction k with
  | zero => exact ⟨p,hp⟩
  | succ k ih =>
    obtain ⟨q,hq⟩ := ih
    exact ⟨.unary q,hq⟩

/-- The target value of the last retained height may be below the terminal
root height, leaving the root level unbranched. -/
theorem exists_lift (f : ℕ → ℕ) (hf : StrictMono f) (n t : ℕ) (ht : f n≤t) :
    ∃ p : Lift n t, p.Moves f := by
  have go (k : ℕ) : ∃ p : Lift k (f k), p.Moves f := by
    induction k with
    | zero => exact top_pad .atom f trivial _ (Nat.zero_le _)
    | succ k ih =>
      have hpos : 0<f (k+1) := (Nat.zero_le _).trans_lt (hf (Nat.lt_succ_self k))
      obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      have hh : f k < f (k+1) := hf (Nat.lt_succ_self k)
      have hlo : f k≤m := Nat.le_of_lt_succ (hm ▸ hh)
      obtain ⟨p,hp⟩ := ih
      obtain ⟨q,hq⟩ := top_pad p f hp _ hlo
      rw [hm]
      exact ⟨.branch q,hq,hm⟩
  obtain ⟨p,hp⟩ := go n
  exact top_pad p f hp t ht

def tagsTuple {X : Type} (emit : ℕ → X → List (ℕ × ℕ)) (next : ℕ) :
    (k start : ℕ) → Tuple X k → List (ℕ × ℕ)
  | 0,_,_ => []
  | k+1,s,p => emit s (ofLex p).1 ++ tagsTuple emit next k next (ofLex p).2

/-- Each terminal natural is paired with the preceding physical cut height.
Only the first tag comes from the caller. Proper positive-branching trees
have a terminal in every child, so adjacent children meet at their parent. -/
def tags : (n incoming : ℕ) → Nest ℕ n → List (ℕ × ℕ)
  | 0,s,x => [(s,x)]
  | n+1,s,w => tagsTuple (tags n) (n+1) w.len s w.letters

def retag (f : ℕ → ℕ) (z : ℕ × ℕ) := (f z.1,z.2)

theorem tagsTuple_map {X Y : Type} (f : ℕ → ℕ) (g : X → Y)
    (a : ℕ → X → List (ℕ × ℕ)) (b : ℕ → Y → List (ℕ × ℕ))
    (eq : ∀ s x, b (f s) (g x)=(a s x).map (retag f))
    (d k s : ℕ) (x : Tuple X k) :
    tagsTuple b (f d) k (f s) (mapTuple g k x) = (tagsTuple a d k s x).map (retag f) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    change b (f s) (g (ofLex x).1) ++ tagsTuple b (f d) k (f d) (mapTuple g k (ofLex x).2) = _
    rw [eq,ih]
    exact (List.map_append ..).symm

theorem Lift.tags {n m : ℕ} (p : Lift n m) (f : ℕ → ℕ) (h : p.Moves f) (s : ℕ)
    (x : Nest ℕ n) :
    W19OmegaLadder.tags m (f s) (p.realize x) = (W19OmegaLadder.tags n s x).map (retag f) := by
  induction p generalizing s with
  | atom => rfl
  | @unary n m p ih =>
    change W19OmegaLadder.tags m (f s) (p.realize x) ++ [] = _
    rw [List.append_nil]
    exact ih h s x
  | @branch n m p ih =>
    change tagsTuple (W19OmegaLadder.tags m) (m+1) x.len (f s) (mapTuple _ x.len x.letters) = _
    rw [←h.2]
    exact tagsTuple_map _ _ _ _ (ih h.1) _ _ _ _

theorem tupleAll_map {X Y : Type} (g : X → Y) (P : X → Prop) (Q : Y → Prop)
    (h : ∀ x,P x → Q (g x)) (n : ℕ) (x : Tuple X n) (hp : tupleAll P n x) :
    tupleAll Q n (mapTuple g n x) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨h _ hp.1,ih _ hp.2⟩

theorem Lift.proper {n m : ℕ} (p : Lift n m) (x : Nest ℕ n) (h : Proper n x) :
    Proper m (p.realize x) := by
  induction p with
  | atom => trivial
  | unary p ih => exact ⟨Nat.zero_lt_one,ih _ h,True.intro⟩
  | branch p ih => exact ⟨h.1,tupleAll_map _ _ _ ih _ _ h.2⟩

end
end W19OmegaLadder
