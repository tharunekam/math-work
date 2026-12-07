import VertexInduction
import VertexGeometry

/-! Recover a coded disjoint matching from an actual last vertex of a packing. -/
namespace EFL11.Cyclic.Vertex
open E19Star E19Enum EFL11.PaletteCheck
set_option maxRecDepth 10000

def assembleBits : List Nat → Nat
  | [] => 0
  | i :: rest => 2^i ||| assembleBits rest

theorem assembled (xs : List Nat) (i : Nat) :
    (assembleBits xs).testBit i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [assembleBits]
  | cons a xs ih =>
    simp only [assembleBits,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,
      beq_iff_eq,decide_eq_true_eq,ih,List.mem_cons]
    aesop

theorem bits_bounded (xs : List Nat) (bound : ∀ i ∈ xs, i < 45) :
    assembleBits xs < 2^45 := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    apply Nat.or_lt_two_pow
    · exact Nat.pow_lt_pow_right (by decide) (bound a (by simp))
    · exact ih (fun i hi => bound i (List.mem_cons_of_mem a hi))

def linkIndices (n : Nat) (P : Family) := (List.range 45).filter fun i =>
  decide ((edge i).2<n ∧ starBlock n i ∈ P)

def linkMask (n : Nat) (P : Family) := assembleBits (linkIndices n P)

theorem link_spec (n : Nat) (P : Family) (i : Nat) :
    i ∈ pairsOf (linkMask n P) ↔ i<45 ∧ (edge i).2<n ∧ starBlock n i ∈ P := by
  simp [pairsOf,linkMask,assembled,linkIndices,and_assoc]

theorem link_matching (n : Nat) (nt : n<11) (P : Family) (ok : packing P) :
    IsMatching (linkMask n P) := by
  refine ⟨bits_bounded _ (fun _ hi => List.mem_range.mp (List.mem_filter.mp hi).1),?_⟩
  intro i hi j hj ij
  obtain ⟨il,ib,im⟩ := (link_spec _ _ _).mp hi
  obtain ⟨jl,jb,jm⟩ := (link_spec _ _ _).mp hj
  have A := edge_order ⟨i,il⟩
  have B := edge_order ⟨j,jl⟩
  change (edge i).1 < (edge i).2 ∧ (edge i).2 < 10 at A
  change (edge j).1 < (edge j).2 ∧ (edge j).2 < 10 at B
  have diff : starBlock n i ≠ starBlock n j := fun eqn => ij (star_injective nt il jl ib jb eqn)
  have linear := ok.2 _ im _ jm diff
  have dis (a b : Nat) (al : a<n) (ai : pointOf a ∈ starBlock n i)
      (bj : pointOf b ∈ starBlock n j) : a ≠ b := by
    rintro rfl
    have ne : pointOf a ≠ pointOf n := by
      intro eqn
      have same := congrArg Fin.val eqn
      simp only [point_value a (by omega),point_value n nt] at same
      omega
    have two := two_points _ _ ne _ _ ai (by simp [starBlock]) bj (by simp [starBlock])
    omega
  exact ⟨dis _ _ (by omega) (by simp [starBlock]) (by simp [starBlock]),
    dis _ _ (by omega) (by simp [starBlock]) (by simp [starBlock]),
    dis _ _ ib (by simp [starBlock]) (by simp [starBlock]),
    dis _ _ ib (by simp [starBlock]) (by simp [starBlock])⟩

theorem star_representation (n : Nat) (nt : n < 11) (P : Family) (active : on (n+1) P)
    (pack : packing P) (e : Block) (he : e ∈ P) (inc : pointOf n ∈ e) :
    ∃ i ∈ pairsOf (linkMask n P), starBlock n i = e := by
  classical
  have card : (e.erase (pointOf n)).card = 2 := by rw [Finset.card_erase_of_mem inc,pack.1 e he]
  obtain ⟨a,b,ne,eqn⟩ := Finset.card_eq_two.mp card
  have ab : a ∈ e.erase (pointOf n) := by simp [eqn]
  have bb : b ∈ e.erase (pointOf n) := by simp [eqn]
  have low (x : Point) (hx : x ∈ e.erase (pointOf n)) : x.val<n := by
    obtain ⟨hn,inside⟩ := Finset.mem_erase.mp hx
    have sm := active e he x inside
    have diff : x.val ≠ n := fun eq => hn (Fin.ext (eq.trans (point_value n nt).symm))
    omega
  have al := low a ab
  have bl := low b bb
  have restore : insert (pointOf n) ({a,b} : Block) = e := by
    rw [←eqn,Finset.insert_erase inc]
  have find (u v : Point) (ul : u.val<n) (vl : v.val<n) (lt : u.val<v.val)
      (equality : insert (pointOf n) ({u,v} : Block) = e) :
      ∃ i ∈ pairsOf (linkMask n P), starBlock n i = e := by
    obtain ⟨i,code⟩ := edge_covers ⟨u.val,by omega⟩ ⟨v.val,by omega⟩ lt
    have pu : pointOf u.val = u := Fin.ext (Nat.mod_eq_of_lt u.isLt)
    have pv : pointOf v.val = v := Fin.ext (Nat.mod_eq_of_lt v.isLt)
    have eq : starBlock n i.val = e := by
      apply Eq.trans _ equality
      ext z
      simp [starBlock,code,pu,pv,or_assoc,or_left_comm,or_comm]
    refine ⟨i.val,(link_spec _ _ _).mpr ⟨i.isLt,?_,by simpa only [eq] using he⟩,eq⟩
    simpa [code] using vl
  by_cases lt : a.val < b.val
  · exact find a b al bl lt restore
  · have diff : a.val ≠ b.val := fun eq => ne (Fin.ext eq)
    apply find b a bl al (by omega)
    simpa only [Finset.pair_comm b a] using restore

theorem decode_extension (n : Nat) (hn : n<11) (P : Family) (active : on (n+1) P)
    (pack : packing P) (B : State) (par : decodeState B = avoid (pointOf n) P) :
    decodeState (E19Star.extend n B (linkMask n P)) = P := by
  classical
  ext e
  have formula : e ∈ decodeState (E19Star.extend n B (linkMask n P)) ↔
      e ∈ decodeState B ∨ ∃ i ∈ pairsOf (linkMask n P), starBlock n i = e := by
    simp only [decodeState,system,List.mem_toFinset,List.mem_map,E19Star.extend,List.map_append,
      List.mem_append,List.map_map,Function.comp_apply]
    constructor
    · rintro (old | ⟨i,hi,he⟩)
      · exact Or.inl old
      · have ⟨il,ib,_⟩ := (link_spec _ _ _).mp hi
        have tr := (star_decode ⟨n,hn⟩ ⟨i,il⟩ ib).2
        exact Or.inr ⟨i,hi,tr.symm.trans he⟩
    · rintro (old | ⟨i,hi,he⟩)
      · exact Or.inl old
      · have ⟨il,ib,_⟩ := (link_spec _ _ _).mp hi
        exact Or.inr ⟨i,hi,((star_decode ⟨n,hn⟩ ⟨i,il⟩ ib).2).trans he⟩
  rw [formula,par]
  constructor
  · rintro (h | ⟨i,hi,rfl⟩)
    · exact (Finset.mem_filter.mp h).1
    · exact ((link_spec _ _ _).mp hi).2.2
  · intro h
    by_cases inc : pointOf n ∈ e
    · exact Or.inr (star_representation n hn P active pack e h inc)
    · exact Or.inl (Finset.mem_filter.mpr ⟨h,inc⟩)
end EFL11.Cyclic.Vertex
