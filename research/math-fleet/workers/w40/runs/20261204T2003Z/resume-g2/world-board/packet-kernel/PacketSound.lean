import PacketBoard

namespace W40PacketBoard
open W40PackedBoard

def Bounded (word : Nat) : Prop := ∀ i, room ≤ i → word.testBit i = false
def Sound (v : Nat → Bool) (r : Nat) (t : Trie) : Prop :=
  ∀ l : Lit, (physicalColumn 31 5 t (key l)).testBit r = true → v l.1 = l.2

private theorem shift_index (k : Nat) : k >>> 5 = k/32 :=
  Nat.shiftRight_eq_div_pow k 5
private theorem low_index (k : Nat) : k &&& 31 = k%32 :=
  Nat.and_two_pow_sub_one_eq_mod k 5

private theorem physical_bit (t : Trie) (k r : Nat) (inside : r < room) :
    (physicalColumn 31 5 t k).testBit r =
    (W40MaskTrie.get t (k >>> 5)).testBit (room*(k &&& 31)+r) := by
  simp [physicalColumn,activeMask,Nat.one_shiftLeft,Nat.testBit_shiftRight,inside]

private theorem limit_bounded : Bounded activeMask := by
  intro i outside
  simp [activeMask,Nat.one_shiftLeft,Nat.not_lt.mpr outside]

private theorem incoming_update (t : Trie) (l : Lit) (bits : Nat) :
    incoming 31 5 t l bits = W40TrieUpdate.update t (key l >>> 5)
      (bits <<< (room*(key l &&& 31))) := by
  by_cases z : bits=0
  · subst bits
    simp [incoming,W40TrieUpdate.update]
  · have nz : bits <<< (room*(key l &&& 31)) ≠ 0 := by
      rw [Nat.shiftLeft_eq]
      exact Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero z) (Nat.two_pow_pos _))
    simp only [incoming,W40TrieUpdate.update,if_neg z,if_neg nz]
    cases W40TrieUpdate.updateAux (bits <<< (room*(key l &&& 31))) ((key l >>> 5)+1)
      t (key l >>> 5) <;> rfl

private theorem shifted_source {word q k r : Nat} (hr : r < room)
    (hb : Bounded word) (sameBlock : q >>> 5 = k >>> 5)
    (set : (word <<< (room*(k &&& 31))).testBit (room*(q &&& 31)+r) = true) :
    q=k ∧ word.testBit r = true := by
  simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at set
  obtain ⟨lower,atBit⟩ := set
  have low : q%32 = k%32 := by
    apply Classical.byContradiction
    intro wrong
    have outside : room ≤ room*(q &&& 31)+r-room*(k &&& 31) := by
      simp only [low_index,room] at lower hr ⊢
      omega
    rw [hb _ outside] at atBit
    contradiction
  have eq : q=k := by
    simp only [shift_index] at sameBlock
    omega
  subst q
  exact ⟨rfl,by simpa using atBit⟩

theorem incoming_sound {v : Nat → Bool} {r bits : Nat} {t : Trie} {l : Lit}
    (hr : r < room) (old : Sound v r t) (bounded : Bounded bits)
    (justified : bits.testBit r = true → v l.1=l.2) :
    Sound v r (incoming 31 5 t l bits) := by
  intro q hit
  rw [physical_bit _ _ _ hr,incoming_update,W40TrieUpdate.read_update,W40MaskTrie.get_add] at hit
  by_cases block : key q >>> 5 = key l >>> 5
  · rw [if_pos block,Nat.testBit_or,Bool.or_eq_true] at hit
    rcases hit with born | given
    · exact old q (by rwa [physical_bit _ _ _ hr])
    · obtain ⟨same,yes⟩ := shifted_source hr bounded block given
      have eq := W40MaskTrie.key_injective same
      subst q
      exact justified yes
  · rw [if_neg block] at hit
    exact old q (by rwa [physical_bit _ _ _ hr])

private def falsities (t : Trie) : List Lit → Nat
  | [] => activeMask
  | l::ls => physicalColumn 31 5 t (key (neg l)) &&& falsities t ls

private theorem falsities_bounded (t : Trie) (ls : List Lit) : Bounded (falsities t ls) := by
  induction ls with
  | nil => exact limit_bounded
  | cons l ls ih =>
    intro i hi
    simp [falsities,Nat.testBit_and,ih i hi]

private theorem all_false {v : Nat → Bool} {r : Nat} {t : Trie} (old : Sound v r t)
    (ls : List Lit) (hit : (falsities t ls).testBit r = true) :
    ∀ l ∈ ls, v l.1 ≠ l.2 := by
  induction ls with
  | nil => simp
  | cons x xs ih =>
    simp only [falsities,Nat.testBit_and,Bool.and_eq_true] at hit
    intro l member
    rcases List.mem_cons.mp member with eq|rest
    · subst l
      have h := old (neg x) hit.1
      rcases x with ⟨i,b⟩
      cases b <;> simp_all [neg]
    · exact ih hit.2 l rest

private def visit32 (snap : Trie) : List Lit → List Lit → Trie → Trie
  | _, [], t => t
  | seen,x::xs,t => visit32 snap (x::seen) xs (incoming 31 5 t x (falsities snap (seen++xs)))

private theorem visit_sound {v : Nat → Bool} {r : Nat} {snap : Trie} (hr : r < room)
    (orig : Sound v r snap) (seen xs : List Lit) (t : Trie) (cur : Sound v r t)
    (rowOk : modelsClause v (seen++xs)) : Sound v r (visit32 snap seen xs t) := by
  induction xs generalizing seen t with
  | nil => exact cur
  | cons x xs ih =>
    obtain ⟨l,member,yes⟩ := rowOk
    have cases' : l=x ∨ l ∈ seen++xs := by
      simpa [List.mem_append,or_left_comm,or_assoc] using member
    apply ih (x::seen)
    · apply incoming_sound hr cur (falsities_bounded _ _)
      intro hit
      rcases cases' with same | other
      · simpa [←same] using yes
      · exact False.elim (all_false orig _ hit l other yes)
    · refine ⟨l,?_,yes⟩
      simpa [List.mem_append,or_left_comm,or_assoc] using member

private theorem clipped (t : Trie) (k : Nat) :
    physicalColumn 31 5 t k &&& activeMask = physicalColumn 31 5 t k := by
  simp [physicalColumn,Nat.and_assoc]

private theorem left_clipped (t : Trie) (k : Nat) :
    activeMask &&& physicalColumn 31 5 t k = physicalColumn 31 5 t k := by
  rw [Nat.and_comm,clipped]

private theorem left_chain (t : Trie) (k n : Nat) :
    activeMask &&& (physicalColumn 31 5 t k &&& n) = physicalColumn 31 5 t k &&& n := by
  rw [←Nat.and_assoc,left_clipped]

private theorem swap_and (a b c : Nat) : a &&& (b &&& c) = b &&& (a &&& c) := by
  rw [← Nat.and_assoc,Nat.and_comm a b,Nat.and_assoc]

theorem row_sound {v : Nat → Bool} {r : Nat} (hr : r < room) (t : Trie) (ls : List Lit)
    (old : Sound v r t) (ok : modelsClause v ls) : Sound v r (row 5 31 t ls) := by
  have ref := visit_sound hr old [] ls t old ok
  rcases ls with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,_ | ⟨a,tail⟩⟩⟩⟩⟩
  all_goals first | exact old | simpa [row,visit32,falsities,clipped,left_clipped,left_chain,Nat.and_assoc,swap_and,Nat.and_comm] using ref

theorem sweep_sound {v : Nat → Bool} {r : Nat} (hr : r < room) (t : Trie) (rs : List (List Lit))
    (old : Sound v r t) (ok : ∀ c ∈ rs, modelsClause v c) : Sound v r (sweep 5 rs t) := by
  induction rs generalizing t with
  | nil => exact old
  | cons c rest ih =>
    exact ih _ (row_sound hr _ _ old (ok c (by simp))) (fun l h => ok l (by simp [h]))

private theorem masked_bounded (n : Nat) : Bounded (n &&& activeMask) := by
  intro i hi
  simp [Nat.testBit_and,limit_bounded i hi]

def seedOne (ordinary : Board) (t : Trie) (lit : Lit) : Trie :=
  incoming 31 5 t lit (col ordinary lit &&& activeMask)

def seedFrom (ordinary : Board) : Trie :=
  (List.range 1040).foldl (fun t i => seedOne ordinary (seedOne ordinary t (i,false)) (i,true)) .empty

theorem seedFrom_sound {v : Nat → Bool} {r : Nat} {ordinary : Board} (hr : r < room)
    (old : W40PackedBoard.Good v r ordinary) : Sound v r (seedFrom ordinary) := by
  have push (t : Trie) (l : Lit) (cur : Sound v r t) : Sound v r (seedOne ordinary t l) := by
    apply incoming_sound hr cur (masked_bounded _)
    intro h
    simp only [Nat.testBit_and,Bool.and_eq_true] at h
    exact old l h.1
  have all (ns : List Nat) (t : Trie) (cur : Sound v r t) :
      Sound v r (ns.foldl (fun tree i => seedOne ordinary (seedOne ordinary tree (i,false)) (i,true)) t) := by
    induction ns generalizing t with
    | nil => exact cur
    | cons n rest ih => exact ih _ (push _ _ (push _ _ cur))
  apply all
  intro l hit
  simp [physicalColumn,W40MaskTrie.get] at hit

def packedConflicts (t : Trie) (count : Nat) : Nat :=
  (List.range count).foldl (fun mask i => mask |||
    (physicalColumn 31 5 t (key (i,false)) &&& physicalColumn 31 5 t (key (i,true)))) 0

theorem conflicts_clear {v : Nat → Bool} {r count : Nat} {t : Trie} (old : Sound v r t) :
    (packedConflicts t count).testBit r = false := by
  have disjoint (i : Nat) :
      (physicalColumn 31 5 t (key (i,false)) &&& physicalColumn 31 5 t (key (i,true))).testBit r = false := by
    cases e : (physicalColumn 31 5 t (key (i,false)) &&& physicalColumn 31 5 t (key (i,true))).testBit r with
    | false => rfl
    | true =>
      simp only [Nat.testBit_and,Bool.and_eq_true] at e
      have a := old (i,false) e.1
      have b := old (i,true) e.2
      simp_all
  have go (ls : List Nat) (m : Nat) (hm : m.testBit r = false) :
      (ls.foldl (fun mask i => mask ||| (physicalColumn 31 5 t (key (i,false)) &&&
         physicalColumn 31 5 t (key (i,true)))) m).testBit r = false := by
    induction ls generalizing m with
    | nil => exact hm
    | cons x xs ih => apply ih; simp [Nat.testBit_or,hm,disjoint]
  exact go _ _ (by simp)

end W40PacketBoard
#print axioms W40PacketBoard.seedFrom_sound
#print axioms W40PacketBoard.sweep_sound
#print axioms W40PacketBoard.conflicts_clear
