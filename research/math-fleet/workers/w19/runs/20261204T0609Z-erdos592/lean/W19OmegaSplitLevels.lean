/- SPDX-License-Identifier: Apache-2.0
The unselected heights in a stretched finite tree cannot be splitting levels
for any choice of its marked leaves. The physical leaf sequence stays fixed.
-/
import W19OmegaLadder
namespace W19OmegaSplitLevels
open W19OmegaRows W19OmegaTrace W19OmegaLadder Erdos591Proof
noncomputable section

def anyTuple {X : Type} (P : X → Prop) : (k : ℕ) → Tuple X k → Prop
  | 0,_ => False
  | k+1,p => P (ofLex p).1 ∨ anyTuple P k (ofLex p).2

def Branching : (n : ℕ) → Nest ℕ n → ℕ → Prop
  | 0,_,_ => False
  | n+1,w,r => (r=n+1 ∧ 2≤w.len) ∨ anyTuple (fun z => Branching n z r) w.len w.letters

theorem tuple_exists {X : Type} {P : X → Prop} (k : ℕ) (x : Tuple X k) (h : anyTuple P k x) :
    ∃ z, P z := by
  induction k with
  | zero => exact h.elim
  | succ k ih => exact h.elim (fun v => ⟨_,v⟩) (ih _)

theorem level_bounds {n : ℕ} {x : Nest ℕ n} {r : ℕ} (h : Branching n x r) : 0<r ∧ r≤n := by
  induction n with
  | zero => exact h.elim
  | succ n ih =>
    rcases h with ⟨rfl,_⟩|ht
    · exact ⟨Nat.zero_lt_succ _,le_rfl⟩
    · obtain ⟨z,hz⟩ := tuple_exists _ _ ht
      have b := ih (x:=z) hz
      exact ⟨b.1,Nat.le_succ_of_le b.2⟩

theorem tuple_any_map {X Y : Type} (g : X → Y) (P : Y → Prop) (k : ℕ) (x : Tuple X k) :
    anyTuple P k (mapTuple g k x) ↔ anyTuple (fun z => P (g z)) k x := by
  induction k with
  | zero => rfl
  | succ k ih => exact or_congr Iff.rfl (ih _)

theorem tuple_witness {X : Type} {P : X → Prop} (k : ℕ) (x : Tuple X k) (h : anyTuple P k x) :
    ∃ z, P z ∧ ∀ Q : X → Prop, Q z → anyTuple Q k x := by
  induction k with
  | zero => exact h.elim
  | succ k ih =>
    rcases h with h|h
    · exact ⟨_,h,fun _ q => Or.inl q⟩
    · obtain ⟨z,hz,H⟩ := ih _ h
      exact ⟨z,hz,fun Q h => Or.inr (H Q h)⟩

theorem branching_image {n m : ℕ} (p : Lift n m) (f : ℕ → ℕ) (hf : p.Moves f)
    (x : Nest ℕ n) (s : ℕ) (h : Branching m (p.realize x) s) :
    ∃ r, Branching n x r ∧ s=f r := by
  induction p generalizing s with
  | atom => exact h.elim
  | @unary n m p ih =>
    rcases h with ⟨_,bad⟩|hx
    · exact (by change 2≤1 at bad; omega : False).elim
    · exact ih hf _ _ (hx.elim id False.elim)
  | @branch n m p ih =>
    rcases h with ⟨rfl,sz⟩|ht
    · exact ⟨n+1,Or.inl ⟨rfl,sz⟩,hf.2.symm⟩
    · have hh := (tuple_any_map p.realize (fun z => Branching m z s) _ _).mp ht
      obtain ⟨z,hz,mem⟩ := tuple_witness _ _ hh
      obtain ⟨r,hr,hs⟩ := ih hf.1 z s hz
      exact ⟨r,Or.inr (mem _ hr),hs⟩

theorem tuple_leaves_map {X Y : Type} (g : X → Y) (a : X → List ℕ) (b : Y → List ℕ)
    (hb : ∀ x,b (g x)=a x) (k : ℕ) (x : Tuple X k) :
    foldLeaves b k (mapTuple g k x) = foldLeaves a k x := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg₂ (· ++ ·) (hb (ofLex x).1) (ih (ofLex x).2)

theorem same_leaves {n m : ℕ} (p : Lift n m) (x : Nest ℕ n) :
    leaves m (p.realize x)=leaves n x := by
  induction p with
  | atom => rfl
  | @unary n m p ih =>
    change leaves m (p.realize x) ++ [] = _
    rw [List.append_nil,ih]
  | branch p ih => exact tuple_leaves_map p.realize _ _ ih _ _
end
end W19OmegaSplitLevels
