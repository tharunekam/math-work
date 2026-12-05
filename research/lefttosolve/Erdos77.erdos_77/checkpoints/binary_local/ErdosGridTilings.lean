import Mathlib.Algebra.Group.Fin.Basic
import ErdosGridDensePacking

namespace Erdos77Rules

abbrev Tile (m r : ℕ) := (Fin m×Fin m)×(Fin r×Fin r)

private def shuffle {m r : ℕ} [NeZero m] (inc : Fin r↪Fin m)
    (b : Fin m) (i : Fin r) := b+inc i

private def tileMap {U V : Type*} {m r : ℕ} (p : Fin m×Fin r↪U) (q : Fin m×Fin r↪V)
    (row : Fin m→Fin r→Fin m) (back : ∀i,Function.Injective (fun b=>row b i)) : Tile m r↪U×V :=
  ⟨fun z=>(p (z.1.1,z.2.1),q (row z.1.2 z.2.1,z.2.2)),by
    rintro ⟨⟨a,b⟩,⟨i,j⟩⟩ ⟨⟨a',b'⟩,⟨i',j'⟩⟩ eq
    have l : (a,i)=(a',i'):=p.injective (congrArg Prod.fst eq)
    have h : (row b i,j)=(row b' i',j'):=q.injective (congrArg Prod.snd eq)
    have ai : a=a':=congrArg Prod.fst l
    have ii : i=i':=congrArg Prod.snd l
    subst a';subst i'
    exact Prod.ext (Prod.ext rfl (back i (congrArg Prod.fst h))) (Prod.ext rfl (congrArg Prod.snd h))⟩

/-- Every pair of monochromatic blocks gives one full Cartesian rectangle. -/
private theorem cartesian_tiles {U V : Type*} [DecidableEq U] [DecidableEq V] {m r : ℕ}
    (g : Color U) (h : Color V) (f : Bool→Bool→Bool) (c : Bool) (diag : f c c=c)
    (p : Fin m×Fin r↪U) (q : Fin m×Fin r↪V)
    (rp : ∀a,mono g c (fun i=>p (a,i))) (cq : ∀b,mono h c (fun j=>q (b,j))) :
    ∃ e : Tile m r↪U×V,∀ab,mono (gridRule g h f) c (fun ij=>e (ab,ij)) :=by
  let e:=tileMap p q (fun b _=>b) (fun _ _ _ eq=>eq)
  refine ⟨e,?_⟩
  rintro ⟨a,b⟩ ⟨i,j⟩ ⟨i',j'⟩ ne
  change (if p (a,i)=p (a,i') then h (q (b,j)) (q (b,j')) else if q (b,j)=q (b,j') then _ else _)=c
  by_cases first:i=i'
  · subst i';rw [if_pos rfl]
    exact cq b j j' (fun eq=>ne (Prod.ext rfl eq))
  · rw [if_neg (fun eq=>first (congrArg Prod.snd (p.injective eq)))]
    by_cases second:j=j'
    · subst j';rw [if_pos rfl];exact rp a i i' first
    · rw [if_neg (fun eq=>second (congrArg Prod.snd (q.injective eq))),rp a i i' first,cq b j j' second,diag]

private theorem row_tiles {U V : Type*} [DecidableEq U] [DecidableEq V] {m r : ℕ} [NeZero m]
    (inc : Fin r↪Fin m) (g : Color U) (h : Color V) (f : Bool→Bool→Bool) (c d : Bool)
    (const : ∀e,f c e=d) (p : Fin m×Fin r↪U) (q : Fin m×Fin r↪V)
    (rp : ∀a,mono g c (fun i=>p (a,i))) (cq : ∀b,mono h d (fun j=>q (b,j))) :
    ∃ e : Tile m r↪U×V,∀ab,mono (gridRule g h f) d (fun ij=>e (ab,ij)) :=by
  let e:=tileMap p q (shuffle inc) (fun _ _ _ eq=>add_right_cancel eq)
  refine ⟨e,?_⟩
  rintro ⟨a,b⟩ ⟨i,j⟩ ⟨i',j'⟩ ne
  change (if p (a,i)=p (a,i') then h (q (shuffle inc b i,j)) (q (shuffle inc b i',j')) else
    if q (shuffle inc b i,j)=q (shuffle inc b i',j') then _ else _)=d
  by_cases first:i=i'
  · subst i';rw [if_pos rfl]
    exact cq _ j j' (fun eq=>ne (Prod.ext rfl eq))
  · have columns : q (shuffle inc b i,j)≠q (shuffle inc b i',j') :=by
      intro eq
      have aeq : b+inc i=b+inc i' :=congrArg Prod.fst (q.injective eq)
      exact first (inc.injective (add_left_cancel aeq))
    rw [if_neg (fun eq=>first (congrArg Prod.snd (p.injective eq))),if_neg columns,rp a i i' first,const]

private theorem swap_distinct {U V : Type*} [DecidableEq U] [DecidableEq V]
    (g : Color U) (h : Color V) (f : Bool→Bool→Bool) (x y : V×U) (ne:x≠y) :
    gridRule g h f (x.2,x.1) (y.2,y.1)=gridRule h g (fun c d=>f d c) x y :=by
  change (if x.2=y.2 then _ else if x.1=y.1 then _ else _)=
    (if x.1=y.1 then _ else if x.2=y.2 then _ else _)
  by_cases a:x.1=y.1
  · have b:x.2≠y.2:=fun eq=>ne (Prod.ext a eq)
    simp only [if_neg b,if_pos a]
  · by_cases b:x.2=y.2 <;> simp [a,b]

/-- Finite tiling: every rule has m² vertex-disjoint monochromatic
r²-cliques, all of one color. In the constant-row or constant-column
case, cyclic shifts ensure disjointness across the entire tiling. -/
theorem rules_tile {U V : Type*} [DecidableEq U] [DecidableEq V] {m r : ℕ} [NeZero m]
    (le : r≤m) (g : Color U) (h : Color V)
    (packG : ∀c,∃p : Fin m×Fin r↪U,∀a,mono g c (fun i=>p (a,i)))
    (packH : ∀c,∃q : Fin m×Fin r↪V,∀b,mono h c (fun j=>q (b,j)))
    (f : Bool→Bool→Bool) :
    ∃c,∃e : Tile m r↪U×V,∀ab,mono (gridRule g h f) c (fun ij=>e (ab,ij)) :=by
  let inc : Fin r↪Fin m:=⟨Fin.castLE le,fun _ _ eq=>Fin.ext (congrArg Fin.val eq)⟩
  rcases classify f with ⟨c,diag⟩|⟨c,d,row⟩|⟨c,d,col⟩
  · obtain ⟨p,rp⟩:=packG c
    obtain ⟨q,cq⟩:=packH c
    exact ⟨c,cartesian_tiles g h f c diag p q rp cq⟩
  · obtain ⟨p,rp⟩:=packG c
    obtain ⟨q,cq⟩:=packH d
    exact ⟨d,row_tiles inc g h f c d row p q rp cq⟩
  · obtain ⟨p,rp⟩:=packH c
    obtain ⟨q,cq⟩:=packG d
    obtain ⟨e,good⟩:=row_tiles inc h g (fun u v=>f v u) c d col p q rp cq
    let flipped : Tile m r↪U×V:=e.trans (Equiv.prodComm V U).toEmbedding
    refine ⟨d,flipped,?_⟩
    intro ab i j different
    change gridRule g h f ((e (ab,i)).2,(e (ab,i)).1) ((e (ab,j)).2,(e (ab,j)).1)=d
    rw [swap_distinct g h f _ _ (fun eq=>different (congrArg Prod.snd (e.injective eq)))]
    exact good ab i j different

/-- At critical order N, use m=floor(N/(2 floor(k/2))). This packs a
quarter of all grid vertices up to the rounding in m, into disjoint
monochromatic floor(k/2)²-cliques. -/
theorem critical_grid_tiling {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (k n : ℕ) (big : 4≤k)
    (critical : SimpleGraph.diagonalRamsey k-1≤n) (left : n≤Fintype.card V) (right : n≤Fintype.card W)
    (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k) (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k)
    (f : Bool→Bool→Bool) :
    let r:=k/2
    let m:=n/(2*r)
    ∃c,∃e : Tile m r↪V×W,∀ab,mono (gridRule (colorOf G) (colorOf H) f) c (fun ij=>e (ab,ij)) :=by
  let r:=k/2
  let m:=n/(2*r)
  have le:r≤m:=Erdos77Grid.half_blocks_exist k n big critical
  have rpos : 2≤r:=by dsimp only [r];omega
  have mpos : 0<m :=by omega
  letI : NeZero m:=⟨Nat.ne_of_gt mpos⟩
  have a : 2*m*r≤n :=by
    have h:=Nat.div_mul_le_self n (2*r)
    change m*(2*r)≤n at h
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h
  exact rules_tile le (colorOf G) (colorOf H)
    (dense_half_embeddings G k m big (critical.trans left) gr gb (a.trans left))
    (dense_half_embeddings H k m big (critical.trans right) hr hb (a.trans right)) f

end Erdos77Rules

#print axioms Erdos77Rules.rules_tile
#print axioms Erdos77Rules.critical_grid_tiling
