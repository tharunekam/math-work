prelude
import TerminalFamily
import DyadicRowPlacement
import Init.Omega
import Init.RCases

namespace Erdos39.TerminalRows
open Arc123Arithmetic TerminalChain TwoLiftGap DyadicRowPlacement

def value (b : Block) (x : Nat) : Int := mark c p b.origin x

structure Row where
  block : Block
  base : Nat

def placed (t : Nat) (r : Row) (x : Nat) := place (123-t) (value r.block) r.base x
def points (t : Nat) (r : Row) := r.block.ranks.map (placed t r)

def Certified (t : Nat) (bs : List Block) (r : Row) : Prop :=
  r.block ∈ bs ∧ (∃ pool rest, Step t pool r.block rest) ∧
  (points t r).Nodup ∧ (points t r).length=quota (123-t) ∧
  (∀ a ∈ points t r, 2^(123-t)≤a ∧ a<2^((123-t)+1)) ∧
  (∀ x ∈ r.block.ranks, ∀ y ∈ r.block.ranks,
    (placed t r y:Int)-(placed t r x:Int)=value r.block y-value r.block x)

private theorem findStep {i pool bs last} (walk : Chain i pool bs last) :
    ∀ t, i≤t → t<25 → ∃ b ∈ bs, ∃ v w, Step t v b w := by
  induction walk with
  | stop => intro t lo hi; omega
  | @next i pool b tail bs last h _ ih =>
    intro t lo hi
    by_cases eq : t=i
    · subst t; exact ⟨b,List.mem_cons_self,pool,tail,h⟩
    · obtain ⟨d,hd,v,w,hs⟩ := ih t (by omega) hi
      exact ⟨d,List.mem_cons_of_mem _ hd,v,w,hs⟩

private theorem row_exists {pool bs last} (walk : Chain 0 pool bs last) (t : Fin 25) :
    ∃ r, Certified t.val bs r := by
  obtain ⟨b,hb,v,w,hs⟩ := findStep walk t.val (Nat.zero_le _) t.isLt
  have geom := fun x hx y hy hxy => pair_geometry t.isLt hs (x:=x) (y:=y) hx hy hxy
  have hd := hs.2.1
  have hq := hs.2.2.1
  have pos := (quota_spec (123-t.val) (by omega)).1
  have ne : b.ranks ≠ [] := by intro e; rw [e] at hq; simp only [List.length_nil] at hq; omega
  obtain ⟨base,_,nd,len,loc,diff⟩ := row (j:=123-t.val) b.ranks (value b) ne hd (by
    intro x hx y hy hxy
    obtain ⟨hl,hh⟩ := geom x hx y hy hxy
    exact ⟨Int.lt_trans (by decide : (0:Int)<(old:Int)) hl,hh⟩)
  exact ⟨⟨b,base⟩,hb,⟨v,w,hs⟩,nd,len.trans hq,loc,diff⟩

private theorem quota_inj (a b : Fin 25) (h : quota (123-a.val)=quota (123-b.val)) : a=b := by
  have hh : ∀ i k : Fin 25, quota (123-i.val)=quota (123-k.val) → i=k := by decide
  exact hh a b h

private theorem decode {t : Fin 25} {bs r} (h : Certified t.val bs r)
    {a b : Nat} (ha : a∈points t.val r) (hb : b∈points t.val r) (hpos : a<b) :
    ∃ x ∈ r.block.ranks, ∃ y ∈ r.block.ranks, x<y ∧ a=placed t.val r x ∧
      b=placed t.val r y ∧ (b:Int)-(a:Int)=value r.block y-value r.block x ∧
      (old:Int)<(b:Int)-(a:Int) := by
  obtain ⟨_,⟨_,_,hs⟩,_,_,_,d⟩ := h
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
  have eq := d x hx y hy
  have pos : x<y := by
    by_cases xy : x=y
    · subst y; omega
    · by_cases revorder : y<x
      · have rev := (pair_geometry t.isLt hs hy hx revorder).1
        change (old:Int)<value r.block x-value r.block y at rev
        have ho : (0:Int)<(old:Int) := by decide
        omega
      · omega
  have lower := (pair_geometry t.isLt hs hx hy pos).1
  exact ⟨x,hx,y,hy,pos,rfl,rfl,eq,eq.symm ▸ lower⟩

def HasRows : Prop :=
    ∃ rows : Fin 25 → List Nat,
      (∀ t, (rows t).Nodup ∧ (rows t).length=quota (123-t.val) ∧
        ∀ a ∈ rows t, 2^(123-t.val)≤a ∧ a<2^(123-t.val+1)) ∧
      (∀ t, ∀ a ∈ rows t, ∀ b ∈ rows t, a<b → old<b-a) ∧
      (∀ t u, ∀ a ∈ rows t, ∀ b ∈ rows t, ∀ d ∈ rows u, ∀ e ∈ rows u,
        a<b → d<e → b-a=e-d → t=u ∧ a=d ∧ b=e)

theorem from_chain {pool bs last} (walk : Chain 0 pool bs last) : HasRows := by
  let rs (t : Fin 25) := Classical.choose (row_exists walk t)
  have cert (t : Fin 25) : Certified t.val bs (rs t) := Classical.choose_spec (row_exists walk t)
  refine ⟨fun t => points t.val (rs t),?_,?_,?_⟩
  · intro t; obtain ⟨_,_,hd,hl,loc,_⟩ := cert t; exact ⟨hd,hl,loc⟩
  · intro t a ha b hb hab
    obtain ⟨_,_,_,_,_,_,_,_,lo⟩ := decode (cert t) ha hb hab
    omega
  · intro t u a ha b hb d hd e he hab hde hg
    obtain ⟨x,hx,y,hy,hxy,ax,by',g₁,_⟩ := decode (cert t) ha hb hab
    obtain ⟨z,hz,w,hw,_,dz,ew,g₂,_⟩ := decode (cert u) hd he hde
    have eq : value (rs t).block y-value (rs t).block x=
        value (rs u).block w-value (rs u).block z := by omega
    obtain ⟨blocks,yy,xx⟩ := TerminalFamily.difference_unique walk
      (cert t).1 (cert u).1 hy hx hw hz hxy eq
    have rt := (cert t).2.1
    have ru := (cert u).2.1
    obtain ⟨_,_,st⟩ := rt
    obtain ⟨_,_,su⟩ := ru
    have hl := st.2.2.1
    rw [blocks] at hl
    have tu := quota_inj t u (hl.symm.trans su.2.2.1)
    subst u; subst w; subst z
    exact ⟨rfl,ax.trans dz.symm,by'.trans ew.symm⟩

/-- For any starting class inventory of the required size, 25 simultaneous
sets of actual natural numbers meet the terminal quotas in their dyadic
intervals. Every positive within-row difference recovers the row and its
ordered endpoints and exceeds the diameter of the early prefix. -/
theorem family (pool : List Nat) (nd : pool.Nodup) (bound : ∀ x ∈ pool, x<p)
    (len : pool.length=774797628489712) : HasRows := by
  obtain ⟨bs,last,walk,_,_⟩ := terminal_family pool nd bound len
  exact from_chain walk

/-- A concrete starting inventory suffices for unconditional existence. -/
theorem exists_rows : HasRows := by
  obtain ⟨bs,last,walk,_,_⟩ := TerminalFamily.exists_family
  exact from_chain walk

end Erdos39.TerminalRows
