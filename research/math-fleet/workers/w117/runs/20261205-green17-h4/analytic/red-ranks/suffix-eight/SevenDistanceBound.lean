import SevenDistanceNumbers

/-! Seven earlier red sites cannot directly block every position of the following consecutive 17-AP. -/
namespace Green17SevenDistances
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def inner (a b c d e : Nat) : List Nat := [b-2*a,c-2*a,c-2*b,d-2*a,d-2*b,d-2*c,e-2*a,e-2*b,e-2*c,e-2*d]
def markers (a b c d e m : Nat) : List Nat :=
  ([a,b,c,d,e,m] ++ inner a b c d e) ++ [m-2*a,m-2*b,m-2*c,m-2*d,m-2*e]
def endpoint (m x : Nat) := if x≤17 then x else m-2*x

theorem one_endpoint (m x t : Nat) (large : 51<m) (small : t≤17)
    (h : t=x ∨ t=m-2*x) : t=endpoint m x := by
  unfold endpoint
  split <;> omega

theorem seven_miss (a b c d e m : Nat) (a0 : 0<a) (ab : a<b) (bc : b<c)
    (cd : c<d) (de : d<e) (em : e<m) :
    ∃ t : Nat, 1≤t ∧ t≤17 ∧ t∉markers a b c d e m := by
  by_cases bounded : m≤51
  · have ord : ordered (a+1) [b,c,d,e,m] := by simp [ordered] <;> omega
    have h := sound [b,c,d,e,m] (a+1) [a,0] (clear a [0] target) ord
      (every_first a a0 (by omega))
    obtain ⟨t,ht⟩ := Finset.card_pos.mp h
    simp only [finish,clear,Finset.mem_erase, target, Finset.mem_Icc,
      Nat.mul_zero, Nat.sub_zero] at ht
    refine ⟨t,by tauto,by tauto,?_⟩
    simp only [markers,inner,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
    tauto
  · by_contra no
    let small := inner a b c d e ++ [endpoint m a,endpoint m b,endpoint m c,endpoint m d,endpoint m e]
    have covers : target⊆small.toFinset := by
      intro t inTarget
      have range : 1≤t ∧ t≤17 := Finset.mem_Icc.mp inTarget
      have marked : t∈markers a b c d e m := by
        by_contra miss
        exact no ⟨t,range.1,range.2,miss⟩
      have collapse (x : Nat) : t=x ∨ t=m-2*x → t=endpoint m x :=
        one_endpoint m x t (by omega) range.2
      simp only [markers,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at marked
      change t∈(inner a b c d e ++ [endpoint m a,endpoint m b,endpoint m c,endpoint m d,endpoint m e]).toFinset
      simp only [List.mem_toFinset,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
      rcases marked with front|back
      · rcases front with front|within
        · rcases front with ha|hb|hc|hd|he|hm
          · exact Or.inr (Or.inl (collapse a (Or.inl ha)))
          · exact Or.inr (Or.inr (Or.inl (collapse b (Or.inl hb))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (collapse c (Or.inl hc)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (collapse d (Or.inl hd))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (collapse e (Or.inl he))))))
          · omega
        · exact Or.inl within
      · rcases back with ha|hb|hc|hd|he
        · exact Or.inr (Or.inl (collapse a (Or.inr ha)))
        · exact Or.inr (Or.inr (Or.inl (collapse b (Or.inr hb))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (collapse c (Or.inr hc)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (collapse d (Or.inr hd))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (collapse e (Or.inr he))))))
    have h := Finset.card_le_card covers
    have bound := List.toFinset_card_le small
    have size : small.length=15 := rfl
    have all : target.card=17 := by decide
    omega


def directFree (xs : List Nat) : Bool :=
  xs.all (fun a => xs.all (fun b => decide (a<b → 2*b-a∉xs)))

theorem eight_suffices : ∃ xs : List Nat, xs.length=8 ∧ xs.Nodup ∧ directFree xs=true ∧
    ∀ t : Nat, 1≤t → t≤17 → ∃ a∈xs, ∃ b∈xs, a=2*b+t := by
  refine ⟨[0,1,3,4,12,13,16,17],rfl,by decide,by decide,?_⟩
  intro t lo hi
  have domain : t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 ∨ t=12 ∨ t=13 ∨ t=14 ∨ t=15 ∨ t=16 ∨ t=17 := by omega
  rcases domain with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst t
  · exact ⟨1,by decide,0,by decide,by decide⟩
  · exact ⟨4,by decide,1,by decide,by decide⟩
  · exact ⟨3,by decide,0,by decide,by decide⟩
  · exact ⟨4,by decide,0,by decide,by decide⟩
  · exact ⟨13,by decide,4,by decide,by decide⟩
  · exact ⟨12,by decide,3,by decide,by decide⟩
  · exact ⟨13,by decide,3,by decide,by decide⟩
  · exact ⟨16,by decide,4,by decide,by decide⟩
  · exact ⟨17,by decide,4,by decide,by decide⟩
  · exact ⟨12,by decide,1,by decide,by decide⟩
  · exact ⟨13,by decide,1,by decide,by decide⟩
  · exact ⟨12,by decide,0,by decide,by decide⟩
  · exact ⟨13,by decide,0,by decide,by decide⟩
  · exact ⟨16,by decide,1,by decide,by decide⟩
  · exact ⟨17,by decide,1,by decide,by decide⟩
  · exact ⟨16,by decide,0,by decide,by decide⟩
  · exact ⟨17,by decide,0,by decide,by decide⟩

#print axioms eight_suffices

#print axioms seven_miss
end Green17SevenDistances
