import Std

/-! A triangle-free graph with six vertices and degree two is a six-cycle.
The proof rules out smaller closed components by the finite pigeonhole principle. -/
namespace Ramsey552.SixLinks
abbrev V := Fin 6

structure Local (A : V→V→Prop) : Prop where
  sym : ∀{x y},A x y→A y x
  loopless : ∀x,¬A x x
  two : ∀x,∃u v,u≠v ∧ ∀y,A x y ↔ y=u ∨ y=v
  notri : ∀{x y z},A x y→A y z→A z x→False

private theorem at_most {A : V→V→Prop} (l : Local A) {x a b : V} (ab : a≠b)
    (ea : A x a) (eb : A x b) {y : V} (ed : A x y) : y=a ∨ y=b := by
  obtain ⟨u,v,_,each⟩ := l.two x
  have p := (each a).mp ea
  have q := (each b).mp eb
  have r := (each y).mp ed
  grind

private theorem next {A : V→V→Prop} (l : Local A) (a b : V) :
    ∃c,A b c ∧ c≠a := by
  obtain ⟨x,y,ne,p⟩ := l.two b
  by_cases eq : x=a
  · exact ⟨y,(p y).mpr (Or.inr rfl),fun e=>ne (eq.trans e.symm)⟩
  · exact ⟨x,(p x).mpr (Or.inl rfl),eq⟩

private theorem size {xs : List V} (nd : xs.Nodup) : xs.length≤6 := by
  have e := nd.length_le_of_subset (l₂:=List.finRange 6) (fun v _=>List.mem_finRange v)
  simpa using e

private theorem closed {A : V→V→Prop} (l : Local A) (xs : List V) (nd : xs.Nodup)
    (lo : 4≤xs.length) (hi : xs.length<6)
    (saturated : ∀x∈xs,∀ y,A x y→y∈xs) : False := by
  have outside : ∃x:V,x∉xs := by
    apply Classical.byContradiction
    intro no
    have sub : List.finRange 6 ⊆ xs := by
      intro x _
      apply Classical.byContradiction
      exact fun e=>no ⟨x,e⟩
    have bad := (List.nodup_finRange 6).length_le_of_subset sub
    simp at bad
    omega
  obtain ⟨x,out⟩ := outside
  obtain ⟨u,v,uv,each⟩ := l.two x
  have xu := (each u).mpr (Or.inl rfl)
  have xv := (each v).mpr (Or.inr rfl)
  have uout : u∉xs := fun ins=>out (saturated _ ins _ (l.sym xu))
  have vout : v∉xs := fun ins=>out (saturated _ ins _ (l.sym xv))
  have nu : x≠u := fun eq=>l.loopless x (eq ▸ xu)
  have nv : x≠v := fun eq=>l.loopless x (eq ▸ xv)
  have nd0 : (x::u::v::xs).Nodup := by simp [nd,uv,uout,vout,nu,nv,out]
  have cap := size nd0
  simp at cap
  omega

private theorem no4 {A : V→V→Prop} (l : Local A) {a b c d : V} (nd : [a,b,c,d].Nodup)
    (ab : A a b) (bc : A b c) (cd : A c d) (da : A d a) : False := by
  apply closed l [a,b,c,d] nd (by simp) (by simp)
  have ac : a≠c := by simp at nd;grind
  have bd : b≠d := by simp at nd;grind
  intro x mem y xy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem ⊢
  rcases mem with rfl|rfl|rfl|rfl
  · have e:=at_most l bd ab (l.sym da) xy;grind
  · have e:=at_most l ac (l.sym ab) bc xy;grind
  · have e:=at_most l bd (l.sym bc) cd xy;grind
  · have e:=at_most l ac da (l.sym cd) xy;grind

private theorem no5 {A : V→V→Prop} (l : Local A) {a b c d e : V} (nd : [a,b,c,d,e].Nodup)
    (ab : A a b) (bc : A b c) (cd : A c d) (de : A d e) (ea : A e a) : False := by
  apply closed l [a,b,c,d,e] nd (by simp) (by simp)
  have be : b≠e := by simp at nd;grind
  have ac : a≠c := by simp at nd;grind
  have bd : b≠d := by simp at nd;grind
  have ce : c≠e := by simp at nd;grind
  have ad : a≠d := by simp at nd;grind
  intro x mem y xy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem ⊢
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · have p:=at_most l be ab (l.sym ea) xy;grind
  · have p:=at_most l ac (l.sym ab) bc xy;grind
  · have p:=at_most l bd (l.sym bc) cd xy;grind
  · have p:=at_most l ce (l.sym cd) de xy;grind
  · have p:=at_most l ad ea (l.sym de) xy;grind

theorem cycle {A : V→V→Prop} (l : Local A) :
    ∃a b c d e f : V,[a,b,c,d,e,f].Nodup ∧ A a b ∧ A b c ∧ A c d ∧ A d e ∧ A e f ∧ A f a := by
  let a : V := 0
  obtain ⟨b,ab,_⟩ := next l a a
  obtain ⟨c,bc,ca⟩ := next l a b
  obtain ⟨d,cd,db⟩ := next l b c
  obtain ⟨e,de,ec⟩ := next l c d
  obtain ⟨f,ef,fd⟩ := next l d e
  obtain ⟨g,fg,ge⟩ := next l e f
  have edge_ne {x y : V} (e : A x y) : x≠y := by rintro rfl;exact l.loopless _ e
  have dist3 {x y z w : V} (xy:A x y) (yz:A y z) (zw:A z w) : x≠w := by
    rintro rfl;exact l.notri xy yz zw
  have nd4 {u v w x : V} (uv:A u v) (vw:A v w) (wx:A w x) (uw:u≠w) (vx:v≠x) :
      [u,v,w,x].Nodup := by simp [edge_ne uv,edge_ne vw,edge_ne wx,uw,vx,dist3 uv vw wx]
  have nd5 {u v w x y : V} (uv:A u v) (vw:A v w) (wx:A w x) (xy:A x y)
      (uw:u≠w) (vx:v≠x) (wy:w≠y) : [u,v,w,x,y].Nodup := by
    have uy : u≠y := by rintro rfl;exact no4 l (nd4 uv vw wx uw vx) uv vw wx xy
    simp [edge_ne uv,edge_ne vw,edge_ne wx,edge_ne xy,uw,vx,wy,uy,dist3 uv vw wx,dist3 vw wx xy]
  have five := nd5 ab bc cd de ca.symm db.symm ec.symm
  have lastfive := nd5 bc cd de ef db.symm ec.symm fd.symm
  have af : a≠f := by rintro rfl;exact no5 l five ab bc cd de ef
  have six : [a,b,c,d,e,f].Nodup := by simp at five lastfive ⊢;grind
  have bg : b≠g := by rintro rfl;exact no5 l lastfive bc cd de ef fg
  have cg : c≠g := by rintro rfl;exact no4 l (nd4 cd de ef ec.symm fd.symm) cd de ef fg
  have ag : a=g := by
    apply Classical.byContradiction
    intro diff
    have n7 : (g::[a,b,c,d,e,f]).Nodup := by
      simp [six,Ne.symm diff,Ne.symm bg,Ne.symm cg,Ne.symm (dist3 de ef fg),ge,Ne.symm (edge_ne fg)]
    have cap := size n7;simp at cap
  exact ⟨a,b,c,d,e,f,six,ab,bc,cd,de,ef,ag ▸ fg⟩

#print axioms cycle
end Ramsey552.SixLinks
