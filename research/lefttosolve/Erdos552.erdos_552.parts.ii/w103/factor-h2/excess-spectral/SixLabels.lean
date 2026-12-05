import SixFrame

/-! Sixteen distinct quotient vertices determined by their adjacencies to
a fixed six-cycle neighborhood. -/
namespace Ramsey552.SixLabels
open SixFrame

def ix (n : Nat) : Fin 6 := ⟨n%6,by omega⟩
def pos (i : Fin 6) : Fin 16 := ⟨i.val+1,by omega⟩
def left (a : Fin 16) : Fin 6 := ix (if a.val<13 then a.val-7 else a.val-13)
def right (a : Fin 16) : Fin 6 := ix ((left a).val+(if a.val<13 then 1 else 3))

def footprint (a : Fin 16) (i : Fin 6) : Prop :=
  if a.val=0 then True else if a.val<7 then ring (ix (a.val-1)) i else i=left a ∨ i=right a

instance (a : Fin 16) (i : Fin 6) : Decidable (footprint a i) := by unfold footprint;infer_instance

private theorem separated : ∀a b:Fin 16,(∀i:Fin 6,footprint a i ↔ footprint b i)→a=b := by decide

private theorem outside {Y : Type} {A : Y→Y→Prop} (p : Parameters A) (o : Y) (c : Chart A o)
    (a : Fin 16) (lo : 7≤a.val) :
    ∃z, ∀i,A z (c.node i) ↔ i=left a ∨ i=right a := by
  have ends : ∀r:Fin 16,7≤r.val→left r≠right r := by decide
  have diff : c.node (left a)≠c.node (right a) := fun e=>ends a lo (c.inj _ _ e)
  have nb (i : Fin 6) : A o (c.node i) := (c.covers _).mpr ⟨i,rfl⟩
  obtain ⟨f,g,fg,all⟩ := p.two diff
  have oo := (all o).mp ⟨p.sym (nb _),p.sym (nb _)⟩
  have second : ∃z,z≠o ∧ A z (c.node (left a)) ∧ A z (c.node (right a)) := by
    rcases oo with eq|eq
    · have z:=(all g).mpr (Or.inr rfl)
      exact ⟨g,fun e=>fg (eq.symm.trans e.symm),p.sym z.1,p.sym z.2⟩
    · have z:=(all f).mpr (Or.inl rfl)
      exact ⟨f,fun e=>fg (e.trans eq),p.sym z.1,p.sym z.2⟩
  obtain ⟨z,zo,zl,zr⟩:=second
  obtain ⟨u,v,_,hit⟩:=p.two zo
  have l:=(hit (c.node (left a))).mp ⟨zl,nb _⟩
  have r:=(hit (c.node (right a))).mp ⟨zr,nb _⟩
  refine ⟨z,fun i=>⟨?_,?_⟩⟩
  · intro ed
    have co:=(hit (c.node i)).mp ⟨ed,nb i⟩
    have which : c.node i=c.node (left a) ∨ c.node i=c.node (right a) := by grind
    exact which.elim (fun e=>Or.inl (c.inj _ _ e)) (fun e=>Or.inr (c.inj _ _ e))
  · rintro (rfl|rfl);exact zl;exact zr

theorem frame {Y : Type} {A : Y→Y→Prop} (p : Parameters A) (o : Y) :
    ∃v:Fin 16→Y,(∀i j,v i=v j→i=j) ∧ ∀a i,A (v a) (v (pos i)) ↔ footprint a i := by
  obtain ⟨c⟩:=chart p o
  let v := fun a:Fin 16=>if a.val=0 then o else if h:a.val<7 then c.node (ix (a.val-1))
    else (outside p o c a (by omega)).choose
  have u (i : Fin 6) : v (pos i)=c.node i := by
    have nz : (pos i).val≠0 := by change i.val+1≠0;omega
    have lt : (pos i).val<7 := by change i.val+1<7;omega
    have eq : ix ((pos i).val-1)=i := by apply Fin.ext;simp [ix,pos,Nat.mod_eq_of_lt i.isLt]
    simp only [v,if_neg nz,dif_pos lt,eq]
  have fp (a : Fin 16) (i : Fin 6) : A (v a) (v (pos i)) ↔ footprint a i := by
    rw [u]
    by_cases z:a.val=0
    · simp only [v,footprint,if_pos z,iff_true];exact (c.covers _).mpr ⟨i,rfl⟩
    · by_cases lo:a.val<7
      · simp only [v,footprint,if_neg z,dif_pos lo,if_pos lo];exact c.within _ _
      · simpa only [v,footprint,if_neg z,dif_neg lo,if_neg lo] using
          (outside p o c a (by omega)).choose_spec i
  refine ⟨v,?_,fp⟩
  intro a b eq
  exact separated a b (fun i=>by rw [←fp,←fp,eq])

#print axioms frame
end Ramsey552.SixLabels
