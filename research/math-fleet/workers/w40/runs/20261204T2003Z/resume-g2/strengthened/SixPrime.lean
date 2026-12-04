import W40SemanticBase
set_option maxRecDepth 10000
namespace W40SixPrime
open W40Atoms W40Rules W40Coloring W40LeafSemantic
theorem prime0 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 1) (v 2) = true) → (¬ h (v 0) (v 1) (v 3) = true) → (h (v 1) (v 2) (v 4) = true) → (h (v 3) (v 4) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a2 := atomValue h (color (v 0) (v 1) (v 3)) = true
    let a15 := atomValue h (color (v 0) (v 2) (v 3)) = true
    let a16 := atomValue h (color (v 0) (v 2) (v 4)) = true
    let a107 := atomValue h (color (v 1) (v 2) (v 4)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    let a209 := atomValue h (color (v 2) (v 4) (v 5)) = true
    let a275 := atomValue h (color (v 3) (v 4) (v 5)) = true
    have c2 : (a1) → (¬ a2) → (a15) → False := sound hp hn he (.packet (v 0) (v 1) (v 2) (v 3) 0 true) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 3 (by decide)⟩)
    have c14 : (a1) → (¬ a16) → (a107) → False := sound hp hn he (.packet (v 0) (v 1) (v 2) (v 4) 2 true) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 4 (by decide)⟩)
    have c51 : (¬ a15) → (a16) → (¬ a197) → False := sound hp hn he (.packet (v 0) (v 2) (v 3) (v 4) 1 false) (⟨ord 0 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide)⟩)
    have c118 : (a197) → (¬ a209) → (a275) → False := sound hp hn he (.packet (v 2) (v 3) (v 4) (v 5) 2 true) (⟨ord 2 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    have c123 : (a1) → (a107) → (a209) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 2) (v 4) (v 5)) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (¬ a15) := fun x => c2 z0 z1 x
    have u1 : (a16) := Classical.byContradiction (fun x => c14 z0 x z2)
    have u2 : (a197) := Classical.byContradiction (fun x => c51 u0 u1 x)
    have u3 : (a209) := Classical.byContradiction (fun x => c118 u2 x z3)
    c123 z0 z2 u3
#print axioms prime0
theorem prime1 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (¬ h (v 0) (v 1) (v 2) = true) → (h (v 0) (v 1) (v 3) = true) → (h (v 2) (v 3) (v 4) = true) → (h (v 3) (v 4) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a2 := atomValue h (color (v 0) (v 1) (v 3)) = true
    let a106 := atomValue h (color (v 1) (v 2) (v 3)) = true
    let a119 := atomValue h (color (v 1) (v 3) (v 4)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    let a275 := atomValue h (color (v 3) (v 4) (v 5)) = true
    have c3 : (¬ a1) → (a2) → (¬ a106) → False := sound hp hn he (.packet (v 0) (v 1) (v 2) (v 3) 1 false) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 3 (by decide)⟩)
    have c86 : (a106) → (¬ a119) → (a197) → False := sound hp hn he (.packet (v 1) (v 2) (v 3) (v 4) 2 true) (⟨ord 1 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide)⟩)
    have c124 : (a2) → (a119) → (a275) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 3) (v 4) (v 5)) (⟨ord 0 1 (by decide), ord 1 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a106) := Classical.byContradiction (fun x => c3 z0 z1 x)
    have u1 : (a119) := Classical.byContradiction (fun x => c86 u0 x z2)
    c124 z1 u1 z3
#print axioms prime1
theorem prime2 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 1) (v 2) = true) → (¬ h (v 0) (v 2) (v 3) = true) → (h (v 1) (v 2) (v 4) = true) → (h (v 3) (v 4) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a15 := atomValue h (color (v 0) (v 2) (v 3)) = true
    let a16 := atomValue h (color (v 0) (v 2) (v 4)) = true
    let a107 := atomValue h (color (v 1) (v 2) (v 4)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    let a209 := atomValue h (color (v 2) (v 4) (v 5)) = true
    let a275 := atomValue h (color (v 3) (v 4) (v 5)) = true
    have c14 : (a1) → (¬ a16) → (a107) → False := sound hp hn he (.packet (v 0) (v 1) (v 2) (v 4) 2 true) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 4 (by decide)⟩)
    have c51 : (¬ a15) → (a16) → (¬ a197) → False := sound hp hn he (.packet (v 0) (v 2) (v 3) (v 4) 1 false) (⟨ord 0 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide)⟩)
    have c118 : (a197) → (¬ a209) → (a275) → False := sound hp hn he (.packet (v 2) (v 3) (v 4) (v 5) 2 true) (⟨ord 2 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    have c123 : (a1) → (a107) → (a209) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 2) (v 4) (v 5)) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a16) := Classical.byContradiction (fun x => c14 z0 x z2)
    have u1 : (a197) := Classical.byContradiction (fun x => c51 z1 u0 x)
    have u2 : (a209) := Classical.byContradiction (fun x => c118 u1 x z3)
    c123 z0 z2 u2
#print axioms prime2
theorem prime3 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 1) (v 2) = true) → (h (v 0) (v 2) (v 3) = true) → (h (v 1) (v 3) (v 4) = true) → (h (v 3) (v 4) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a2 := atomValue h (color (v 0) (v 1) (v 3)) = true
    let a15 := atomValue h (color (v 0) (v 2) (v 3)) = true
    let a119 := atomValue h (color (v 1) (v 3) (v 4)) = true
    let a275 := atomValue h (color (v 3) (v 4) (v 5)) = true
    have c2 : (a1) → (¬ a2) → (a15) → False := sound hp hn he (.packet (v 0) (v 1) (v 2) (v 3) 0 true) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 3 (by decide)⟩)
    have c124 : (a2) → (a119) → (a275) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 3) (v 4) (v 5)) (⟨ord 0 1 (by decide), ord 1 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a2) := Classical.byContradiction (fun x => c2 z0 x z1)
    c124 u0 z2 z3
#print axioms prime3
theorem prime4 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 1) (v 2) = true) → (¬ h (v 0) (v 3) (v 4) = true) → (h (v 1) (v 2) (v 4) = true) → (h (v 2) (v 3) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a2 := atomValue h (color (v 0) (v 1) (v 3)) = true
    let a3 := atomValue h (color (v 0) (v 1) (v 4)) = true
    let a28 := atomValue h (color (v 0) (v 3) (v 4)) = true
    let a106 := atomValue h (color (v 1) (v 2) (v 3)) = true
    let a107 := atomValue h (color (v 1) (v 2) (v 4)) = true
    let a119 := atomValue h (color (v 1) (v 3) (v 4)) = true
    let a198 := atomValue h (color (v 2) (v 3) (v 5)) = true
    have c12 : (a1) → (¬ a3) → (a107) → False := sound hp hn he (.packet (v 0) (v 1) (v 2) (v 4) 1 true) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 4 (by decide)⟩)
    have c25 : (¬ a2) → (a3) → (¬ a28) → False := sound hp hn he (.packet (v 0) (v 1) (v 3) (v 4) 0 false) (⟨ord 0 1 (by decide), ord 1 3 (by decide), ord 3 4 (by decide)⟩)
    have c30 : (a2) → (¬ a28) → (a119) → False := sound hp hn he (.packet (v 0) (v 1) (v 3) (v 4) 2 true) (⟨ord 0 1 (by decide), ord 1 3 (by decide), ord 3 4 (by decide)⟩)
    have c81 : (¬ a106) → (a107) → (¬ a119) → False := sound hp hn he (.packet (v 1) (v 2) (v 3) (v 4) 0 false) (⟨ord 1 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide)⟩)
    have c122 : (a1) → (a106) → (a198) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 2) (v 3) (v 5)) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 3 (by decide), ord 3 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a3) := Classical.byContradiction (fun x => c12 z0 x z2)
    have u1 : (a2) := Classical.byContradiction (fun x => c25 x u0 z1)
    have u2 : (¬ a119) := fun x => c30 u1 z1 x
    have u3 : (a106) := Classical.byContradiction (fun x => c81 x z2 u2)
    c122 z0 u3 z3
#print axioms prime4
theorem prime5 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 1) (v 2) = true) → (¬ h (v 0) (v 3) (v 4) = true) → (h (v 1) (v 2) (v 5) = true) → (¬ h (v 3) (v 4) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a28 := atomValue h (color (v 0) (v 3) (v 4)) = true
    let a108 := atomValue h (color (v 1) (v 2) (v 5)) = true
    let a275 := atomValue h (color (v 3) (v 4) (v 5)) = true
    let a577 := atomValue h (auxiliary 3 (v 0) (v 5)) = true
    let a578 := atomValue h (auxiliary 2 (v 0) (v 5)) = true
    have c151 : (a577) → (a578) → False := sound hp hn he (.joined44 (v 0) (v 5)) (ord 0 5 (by decide))
    have c153 : (a1) → (a108) → (¬ a577) → False := sound hp hn he (.end4True (v 0) (v 1) (v 2) (v 5)) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 5 (by decide)⟩)
    have c164 : (¬ a28) → (¬ a275) → (¬ a578) → False := sound hp hn he (.end4False (v 0) (v 3) (v 4) (v 5)) (⟨ord 0 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a577) := Classical.byContradiction (fun x => c153 z0 z2 x)
    have u1 : (a578) := Classical.byContradiction (fun x => c164 z1 z3 x)
    c151 u0 u1
#print axioms prime5
theorem prime6 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (¬ h (v 0) (v 1) (v 2) = true) → (h (v 0) (v 3) (v 4) = true) → (¬ h (v 1) (v 2) (v 5) = true) → (h (v 3) (v 4) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a28 := atomValue h (color (v 0) (v 3) (v 4)) = true
    let a108 := atomValue h (color (v 1) (v 2) (v 5)) = true
    let a275 := atomValue h (color (v 3) (v 4) (v 5)) = true
    let a577 := atomValue h (auxiliary 3 (v 0) (v 5)) = true
    let a578 := atomValue h (auxiliary 2 (v 0) (v 5)) = true
    have c151 : (a577) → (a578) → False := sound hp hn he (.joined44 (v 0) (v 5)) (ord 0 5 (by decide))
    have c154 : (¬ a1) → (¬ a108) → (¬ a578) → False := sound hp hn he (.end4False (v 0) (v 1) (v 2) (v 5)) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 5 (by decide)⟩)
    have c163 : (a28) → (a275) → (¬ a577) → False := sound hp hn he (.end4True (v 0) (v 3) (v 4) (v 5)) (⟨ord 0 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a578) := Classical.byContradiction (fun x => c154 z0 z2 x)
    have u1 : (a577) := Classical.byContradiction (fun x => c163 z1 z3 x)
    c151 u1 u0
#print axioms prime6
theorem prime7 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (¬ h (v 0) (v 1) (v 2) = true) → (h (v 0) (v 3) (v 5) = true) → (¬ h (v 1) (v 2) (v 4) = true) → (¬ h (v 2) (v 4) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a29 := atomValue h (color (v 0) (v 3) (v 5)) = true
    let a107 := atomValue h (color (v 1) (v 2) (v 4)) = true
    let a209 := atomValue h (color (v 2) (v 4) (v 5)) = true
    let a579 := atomValue h (auxiliary 1 (v 0) (v 5)) = true
    let a580 := atomValue h (auxiliary 4 (v 0) (v 5)) = true
    have c152 : (a579) → (a580) → False := sound hp hn he (.joined35 (v 0) (v 5)) (ord 0 5 (by decide))
    have c167 : (a29) → (¬ a579) → False := sound hp hn he (.end3True (v 0) (v 3) (v 5)) (⟨ord 0 3 (by decide), ord 3 5 (by decide)⟩)
    have c170 : (¬ a1) → (¬ a107) → (¬ a209) → (¬ a580) → False := sound hp hn he (.end5False (v 0) (v 1) (v 2) (v 4) (v 5)) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a579) := Classical.byContradiction (fun x => c167 z1 x)
    have u1 : (a580) := Classical.byContradiction (fun x => c170 z0 z2 z3 x)
    c152 u0 u1
#print axioms prime7
theorem prime8 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 1) (v 2) = true) → (¬ h (v 0) (v 3) (v 5) = true) → (h (v 1) (v 2) (v 5) = true) → (h (v 2) (v 3) (v 4) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a2 := atomValue h (color (v 0) (v 1) (v 3)) = true
    let a4 := atomValue h (color (v 0) (v 1) (v 5)) = true
    let a29 := atomValue h (color (v 0) (v 3) (v 5)) = true
    let a106 := atomValue h (color (v 1) (v 2) (v 3)) = true
    let a108 := atomValue h (color (v 1) (v 2) (v 5)) = true
    let a120 := atomValue h (color (v 1) (v 3) (v 5)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    have c20 : (a1) → (¬ a4) → (a108) → False := sound hp hn he (.packet (v 0) (v 1) (v 2) (v 5) 1 true) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 5 (by decide)⟩)
    have c33 : (¬ a2) → (a4) → (¬ a29) → False := sound hp hn he (.packet (v 0) (v 1) (v 3) (v 5) 0 false) (⟨ord 0 1 (by decide), ord 1 3 (by decide), ord 3 5 (by decide)⟩)
    have c38 : (a2) → (¬ a29) → (a120) → False := sound hp hn he (.packet (v 0) (v 1) (v 3) (v 5) 2 true) (⟨ord 0 1 (by decide), ord 1 3 (by decide), ord 3 5 (by decide)⟩)
    have c89 : (¬ a106) → (a108) → (¬ a120) → False := sound hp hn he (.packet (v 1) (v 2) (v 3) (v 5) 0 false) (⟨ord 1 2 (by decide), ord 2 3 (by decide), ord 3 5 (by decide)⟩)
    have c121 : (a1) → (a106) → (a197) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 2) (v 3) (v 4)) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a4) := Classical.byContradiction (fun x => c20 z0 x z2)
    have u1 : (a2) := Classical.byContradiction (fun x => c33 x u0 z1)
    have u2 : (¬ a120) := fun x => c38 u1 z1 x
    have u3 : (a106) := Classical.byContradiction (fun x => c89 x z2 u2)
    c121 z0 u3 z3
#print axioms prime8
theorem prime9 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (¬ h (v 0) (v 1) (v 2) = true) → (h (v 0) (v 4) (v 5) = true) → (¬ h (v 1) (v 2) (v 3) = true) → (¬ h (v 2) (v 3) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a40 := atomValue h (color (v 0) (v 4) (v 5)) = true
    let a106 := atomValue h (color (v 1) (v 2) (v 3)) = true
    let a198 := atomValue h (color (v 2) (v 3) (v 5)) = true
    let a579 := atomValue h (auxiliary 1 (v 0) (v 5)) = true
    let a580 := atomValue h (auxiliary 4 (v 0) (v 5)) = true
    have c152 : (a579) → (a580) → False := sound hp hn he (.joined35 (v 0) (v 5)) (ord 0 5 (by decide))
    have c168 : (a40) → (¬ a579) → False := sound hp hn he (.end3True (v 0) (v 4) (v 5)) (⟨ord 0 4 (by decide), ord 4 5 (by decide)⟩)
    have c169 : (¬ a1) → (¬ a106) → (¬ a198) → (¬ a580) → False := sound hp hn he (.end5False (v 0) (v 1) (v 2) (v 3) (v 5)) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 3 (by decide), ord 3 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a579) := Classical.byContradiction (fun x => c168 z1 x)
    have u1 : (a580) := Classical.byContradiction (fun x => c169 z0 z2 z3 x)
    c152 u0 u1
#print axioms prime9
theorem prime10 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 1) (v 2) = true) → (¬ h (v 1) (v 2) (v 3) = true) → (h (v 1) (v 2) (v 4) = true) → (h (v 3) (v 4) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a106 := atomValue h (color (v 1) (v 2) (v 3)) = true
    let a107 := atomValue h (color (v 1) (v 2) (v 4)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    let a209 := atomValue h (color (v 2) (v 4) (v 5)) = true
    let a275 := atomValue h (color (v 3) (v 4) (v 5)) = true
    have c83 : (¬ a106) → (a107) → (¬ a197) → False := sound hp hn he (.packet (v 1) (v 2) (v 3) (v 4) 1 false) (⟨ord 1 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide)⟩)
    have c118 : (a197) → (¬ a209) → (a275) → False := sound hp hn he (.packet (v 2) (v 3) (v 4) (v 5) 2 true) (⟨ord 2 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    have c123 : (a1) → (a107) → (a209) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 2) (v 4) (v 5)) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a197) := Classical.byContradiction (fun x => c83 z1 z2 x)
    have u1 : (a209) := Classical.byContradiction (fun x => c118 u0 x z3)
    c123 z0 z2 u1
#print axioms prime10
theorem prime11 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 1) (v 2) = true) → (h (v 1) (v 2) (v 3) = true) → (h (v 1) (v 3) (v 4) = true) → (h (v 2) (v 4) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a106 := atomValue h (color (v 1) (v 2) (v 3)) = true
    let a107 := atomValue h (color (v 1) (v 2) (v 4)) = true
    let a119 := atomValue h (color (v 1) (v 3) (v 4)) = true
    let a209 := atomValue h (color (v 2) (v 4) (v 5)) = true
    have c82 : (a106) → (¬ a107) → (a119) → False := sound hp hn he (.packet (v 1) (v 2) (v 3) (v 4) 0 true) (⟨ord 1 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide)⟩)
    have c123 : (a1) → (a107) → (a209) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 2) (v 4) (v 5)) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a107) := Classical.byContradiction (fun x => c82 z1 x z2)
    c123 z0 u0 z3
#print axioms prime11
theorem prime12 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 1) (v 2) = true) → (h (v 1) (v 2) (v 3) = true) → (h (v 1) (v 3) (v 4) = true) → (h (v 3) (v 4) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a2 := atomValue h (color (v 0) (v 1) (v 3)) = true
    let a106 := atomValue h (color (v 1) (v 2) (v 3)) = true
    let a119 := atomValue h (color (v 1) (v 3) (v 4)) = true
    let a275 := atomValue h (color (v 3) (v 4) (v 5)) = true
    have c4 : (a1) → (¬ a2) → (a106) → False := sound hp hn he (.packet (v 0) (v 1) (v 2) (v 3) 1 true) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 3 (by decide)⟩)
    have c124 : (a2) → (a119) → (a275) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 3) (v 4) (v 5)) (⟨ord 0 1 (by decide), ord 1 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a2) := Classical.byContradiction (fun x => c4 z0 x z1)
    c124 u0 z2 z3
#print axioms prime12
theorem prime13 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (¬ h (v 0) (v 1) (v 2) = true) → (¬ h (v 1) (v 2) (v 3) = true) → (¬ h (v 2) (v 3) (v 4) = true) → (¬ h (v 3) (v 4) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a106 := atomValue h (color (v 1) (v 2) (v 3)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    let a275 := atomValue h (color (v 3) (v 4) (v 5)) = true
    have c127 : (¬ a1) → (¬ a106) → (¬ a197) → (¬ a275) → False := sound hp hn he (.noFalse6 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    c127 z0 z1 z2 z3
#print axioms prime13
theorem prime14 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 1) (v 2) = true) → (h (v 1) (v 2) (v 3) = true) → (h (v 2) (v 4) (v 5) = true) → (¬ h (v 3) (v 4) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a106 := atomValue h (color (v 1) (v 2) (v 3)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    let a209 := atomValue h (color (v 2) (v 4) (v 5)) = true
    let a275 := atomValue h (color (v 3) (v 4) (v 5)) = true
    have c117 : (¬ a197) → (a209) → (¬ a275) → False := sound hp hn he (.packet (v 2) (v 3) (v 4) (v 5) 2 false) (⟨ord 2 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    have c121 : (a1) → (a106) → (a197) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 2) (v 3) (v 4)) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a197) := Classical.byContradiction (fun x => c117 x z2 z3)
    c121 z0 z1 u0
#print axioms prime14
theorem prime15 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 1) (v 2) = true) → (h (v 1) (v 2) (v 4) = true) → (¬ h (v 1) (v 3) (v 4) = true) → (h (v 2) (v 3) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a106 := atomValue h (color (v 1) (v 2) (v 3)) = true
    let a107 := atomValue h (color (v 1) (v 2) (v 4)) = true
    let a119 := atomValue h (color (v 1) (v 3) (v 4)) = true
    let a198 := atomValue h (color (v 2) (v 3) (v 5)) = true
    have c81 : (¬ a106) → (a107) → (¬ a119) → False := sound hp hn he (.packet (v 1) (v 2) (v 3) (v 4) 0 false) (⟨ord 1 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide)⟩)
    have c122 : (a1) → (a106) → (a198) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 2) (v 3) (v 5)) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 3 (by decide), ord 3 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a106) := Classical.byContradiction (fun x => c81 x z1 z2)
    c122 z0 u0 z3
#print axioms prime15
theorem prime16 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 1) (v 2) = true) → (h (v 1) (v 2) (v 4) = true) → (h (v 1) (v 3) (v 4) = true) → (h (v 3) (v 4) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a2 := atomValue h (color (v 0) (v 1) (v 3)) = true
    let a15 := atomValue h (color (v 0) (v 2) (v 3)) = true
    let a16 := atomValue h (color (v 0) (v 2) (v 4)) = true
    let a107 := atomValue h (color (v 1) (v 2) (v 4)) = true
    let a119 := atomValue h (color (v 1) (v 3) (v 4)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    let a209 := atomValue h (color (v 2) (v 4) (v 5)) = true
    let a275 := atomValue h (color (v 3) (v 4) (v 5)) = true
    have c2 : (a1) → (¬ a2) → (a15) → False := sound hp hn he (.packet (v 0) (v 1) (v 2) (v 3) 0 true) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 3 (by decide)⟩)
    have c14 : (a1) → (¬ a16) → (a107) → False := sound hp hn he (.packet (v 0) (v 1) (v 2) (v 4) 2 true) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 4 (by decide)⟩)
    have c51 : (¬ a15) → (a16) → (¬ a197) → False := sound hp hn he (.packet (v 0) (v 2) (v 3) (v 4) 1 false) (⟨ord 0 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide)⟩)
    have c118 : (a197) → (¬ a209) → (a275) → False := sound hp hn he (.packet (v 2) (v 3) (v 4) (v 5) 2 true) (⟨ord 2 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    have c123 : (a1) → (a107) → (a209) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 2) (v 4) (v 5)) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 4 (by decide), ord 4 5 (by decide)⟩)
    have c124 : (a2) → (a119) → (a275) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 3) (v 4) (v 5)) (⟨ord 0 1 (by decide), ord 1 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a16) := Classical.byContradiction (fun x => c14 z0 x z1)
    have u1 : (¬ a209) := fun x => c123 z0 z1 x
    have u2 : (¬ a2) := fun x => c124 x z2 z3
    have u3 : (¬ a15) := fun x => c2 z0 u2 x
    have u4 : (a197) := Classical.byContradiction (fun x => c51 u3 u0 x)
    c118 u4 u1 z3
#print axioms prime16
theorem prime17 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 1) (v 2) = true) → (h (v 1) (v 2) (v 4) = true) → (¬ h (v 2) (v 3) (v 4) = true) → (h (v 2) (v 3) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a106 := atomValue h (color (v 1) (v 2) (v 3)) = true
    let a107 := atomValue h (color (v 1) (v 2) (v 4)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    let a198 := atomValue h (color (v 2) (v 3) (v 5)) = true
    have c83 : (¬ a106) → (a107) → (¬ a197) → False := sound hp hn he (.packet (v 1) (v 2) (v 3) (v 4) 1 false) (⟨ord 1 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide)⟩)
    have c122 : (a1) → (a106) → (a198) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 2) (v 3) (v 5)) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 3 (by decide), ord 3 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a106) := Classical.byContradiction (fun x => c83 x z1 z2)
    c122 z0 u0 z3
#print axioms prime17
theorem prime18 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 1) (v 2) = true) → (h (v 1) (v 2) (v 4) = true) → (h (v 2) (v 3) (v 4) = true) → (h (v 3) (v 4) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a107 := atomValue h (color (v 1) (v 2) (v 4)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    let a209 := atomValue h (color (v 2) (v 4) (v 5)) = true
    let a275 := atomValue h (color (v 3) (v 4) (v 5)) = true
    have c118 : (a197) → (¬ a209) → (a275) → False := sound hp hn he (.packet (v 2) (v 3) (v 4) (v 5) 2 true) (⟨ord 2 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    have c123 : (a1) → (a107) → (a209) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 2) (v 4) (v 5)) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a209) := Classical.byContradiction (fun x => c118 z2 x z3)
    c123 z0 z1 u0
#print axioms prime18
theorem prime19 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 1) (v 2) = true) → (h (v 1) (v 2) (v 4) = true) → (h (v 2) (v 3) (v 5) = true) → (h (v 3) (v 4) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a107 := atomValue h (color (v 1) (v 2) (v 4)) = true
    let a198 := atomValue h (color (v 2) (v 3) (v 5)) = true
    let a209 := atomValue h (color (v 2) (v 4) (v 5)) = true
    let a275 := atomValue h (color (v 3) (v 4) (v 5)) = true
    have c120 : (a198) → (¬ a209) → (a275) → False := sound hp hn he (.packet (v 2) (v 3) (v 4) (v 5) 3 true) (⟨ord 2 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    have c123 : (a1) → (a107) → (a209) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 2) (v 4) (v 5)) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a209) := Classical.byContradiction (fun x => c120 z2 x z3)
    c123 z0 z1 u0
#print axioms prime19
theorem prime20 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 1) (v 2) = true) → (h (v 1) (v 2) (v 5) = true) → (¬ h (v 1) (v 3) (v 5) = true) → (h (v 2) (v 3) (v 4) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a106 := atomValue h (color (v 1) (v 2) (v 3)) = true
    let a108 := atomValue h (color (v 1) (v 2) (v 5)) = true
    let a120 := atomValue h (color (v 1) (v 3) (v 5)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    have c89 : (¬ a106) → (a108) → (¬ a120) → False := sound hp hn he (.packet (v 1) (v 2) (v 3) (v 5) 0 false) (⟨ord 1 2 (by decide), ord 2 3 (by decide), ord 3 5 (by decide)⟩)
    have c121 : (a1) → (a106) → (a197) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 2) (v 3) (v 4)) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a106) := Classical.byContradiction (fun x => c89 x z1 z2)
    c121 z0 u0 z3
#print axioms prime20
theorem prime21 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 1) (v 2) = true) → (h (v 1) (v 2) (v 5) = true) → (h (v 2) (v 3) (v 4) = true) → (¬ h (v 2) (v 3) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a106 := atomValue h (color (v 1) (v 2) (v 3)) = true
    let a108 := atomValue h (color (v 1) (v 2) (v 5)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    let a198 := atomValue h (color (v 2) (v 3) (v 5)) = true
    have c91 : (¬ a106) → (a108) → (¬ a198) → False := sound hp hn he (.packet (v 1) (v 2) (v 3) (v 5) 1 false) (⟨ord 1 2 (by decide), ord 2 3 (by decide), ord 3 5 (by decide)⟩)
    have c121 : (a1) → (a106) → (a197) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 2) (v 3) (v 4)) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a106) := Classical.byContradiction (fun x => c91 x z1 z3)
    c121 z0 u0 z2
#print axioms prime21
theorem prime22 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 1) (v 2) = true) → (h (v 1) (v 3) (v 4) = true) → (¬ h (v 2) (v 3) (v 4) = true) → (h (v 2) (v 3) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a106 := atomValue h (color (v 1) (v 2) (v 3)) = true
    let a119 := atomValue h (color (v 1) (v 3) (v 4)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    let a198 := atomValue h (color (v 2) (v 3) (v 5)) = true
    have c85 : (¬ a106) → (a119) → (¬ a197) → False := sound hp hn he (.packet (v 1) (v 2) (v 3) (v 4) 2 false) (⟨ord 1 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide)⟩)
    have c122 : (a1) → (a106) → (a198) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 2) (v 3) (v 5)) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 3 (by decide), ord 3 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a106) := Classical.byContradiction (fun x => c85 x z1 z2)
    c122 z0 u0 z3
#print axioms prime22
theorem prime23 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 1) (v 2) = true) → (h (v 1) (v 3) (v 4) = true) → (¬ h (v 2) (v 3) (v 4) = true) → (h (v 2) (v 4) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a107 := atomValue h (color (v 1) (v 2) (v 4)) = true
    let a119 := atomValue h (color (v 1) (v 3) (v 4)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    let a209 := atomValue h (color (v 2) (v 4) (v 5)) = true
    have c87 : (¬ a107) → (a119) → (¬ a197) → False := sound hp hn he (.packet (v 1) (v 2) (v 3) (v 4) 3 false) (⟨ord 1 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide)⟩)
    have c123 : (a1) → (a107) → (a209) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 2) (v 4) (v 5)) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a107) := Classical.byContradiction (fun x => c87 x z1 z2)
    c123 z0 u0 z3
#print axioms prime23
theorem prime24 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 1) (v 2) = true) → (h (v 1) (v 3) (v 4) = true) → (¬ h (v 2) (v 3) (v 4) = true) → (h (v 3) (v 4) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a2 := atomValue h (color (v 0) (v 1) (v 3)) = true
    let a106 := atomValue h (color (v 1) (v 2) (v 3)) = true
    let a119 := atomValue h (color (v 1) (v 3) (v 4)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    let a275 := atomValue h (color (v 3) (v 4) (v 5)) = true
    have c4 : (a1) → (¬ a2) → (a106) → False := sound hp hn he (.packet (v 0) (v 1) (v 2) (v 3) 1 true) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 3 (by decide)⟩)
    have c85 : (¬ a106) → (a119) → (¬ a197) → False := sound hp hn he (.packet (v 1) (v 2) (v 3) (v 4) 2 false) (⟨ord 1 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide)⟩)
    have c124 : (a2) → (a119) → (a275) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 3) (v 4) (v 5)) (⟨ord 0 1 (by decide), ord 1 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a106) := Classical.byContradiction (fun x => c85 x z1 z2)
    have u1 : (¬ a2) := fun x => c124 x z1 z3
    c4 z0 u1 u0
#print axioms prime24
theorem prime25 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 1) (v 2) = true) → (h (v 1) (v 3) (v 4) = true) → (¬ h (v 2) (v 3) (v 5) = true) → (h (v 2) (v 4) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a2 := atomValue h (color (v 0) (v 1) (v 3)) = true
    let a106 := atomValue h (color (v 1) (v 2) (v 3)) = true
    let a119 := atomValue h (color (v 1) (v 3) (v 4)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    let a198 := atomValue h (color (v 2) (v 3) (v 5)) = true
    let a209 := atomValue h (color (v 2) (v 4) (v 5)) = true
    let a275 := atomValue h (color (v 3) (v 4) (v 5)) = true
    have c4 : (a1) → (¬ a2) → (a106) → False := sound hp hn he (.packet (v 0) (v 1) (v 2) (v 3) 1 true) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 3 (by decide)⟩)
    have c85 : (¬ a106) → (a119) → (¬ a197) → False := sound hp hn he (.packet (v 1) (v 2) (v 3) (v 4) 2 false) (⟨ord 1 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide)⟩)
    have c114 : (a197) → (¬ a198) → (a209) → False := sound hp hn he (.packet (v 2) (v 3) (v 4) (v 5) 0 true) (⟨ord 2 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    have c117 : (¬ a197) → (a209) → (¬ a275) → False := sound hp hn he (.packet (v 2) (v 3) (v 4) (v 5) 2 false) (⟨ord 2 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    have c124 : (a2) → (a119) → (a275) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 3) (v 4) (v 5)) (⟨ord 0 1 (by decide), ord 1 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (¬ a197) := fun x => c114 x z2 z3
    have u1 : (a275) := Classical.byContradiction (fun x => c117 u0 z3 x)
    have u2 : (¬ a2) := fun x => c124 x z1 u1
    have u3 : (¬ a106) := fun x => c4 z0 u2 x
    c85 u3 z1 u0
#print axioms prime25
theorem prime26 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 1) (v 2) = true) → (h (v 1) (v 3) (v 4) = true) → (¬ h (v 2) (v 3) (v 5) = true) → (h (v 3) (v 4) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a2 := atomValue h (color (v 0) (v 1) (v 3)) = true
    let a106 := atomValue h (color (v 1) (v 2) (v 3)) = true
    let a119 := atomValue h (color (v 1) (v 3) (v 4)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    let a198 := atomValue h (color (v 2) (v 3) (v 5)) = true
    let a275 := atomValue h (color (v 3) (v 4) (v 5)) = true
    have c4 : (a1) → (¬ a2) → (a106) → False := sound hp hn he (.packet (v 0) (v 1) (v 2) (v 3) 1 true) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 3 (by decide)⟩)
    have c85 : (¬ a106) → (a119) → (¬ a197) → False := sound hp hn he (.packet (v 1) (v 2) (v 3) (v 4) 2 false) (⟨ord 1 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide)⟩)
    have c116 : (a197) → (¬ a198) → (a275) → False := sound hp hn he (.packet (v 2) (v 3) (v 4) (v 5) 1 true) (⟨ord 2 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    have c124 : (a2) → (a119) → (a275) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 3) (v 4) (v 5)) (⟨ord 0 1 (by decide), ord 1 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (¬ a197) := fun x => c116 x z2 z3
    have u1 : (¬ a2) := fun x => c124 x z1 z3
    have u2 : (¬ a106) := fun x => c4 z0 u1 x
    c85 u2 z1 u0
#print axioms prime26
theorem prime27 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 1) (v 2) = true) → (h (v 1) (v 3) (v 4) = true) → (¬ h (v 2) (v 4) (v 5) = true) → (h (v 3) (v 4) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a2 := atomValue h (color (v 0) (v 1) (v 3)) = true
    let a106 := atomValue h (color (v 1) (v 2) (v 3)) = true
    let a119 := atomValue h (color (v 1) (v 3) (v 4)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    let a209 := atomValue h (color (v 2) (v 4) (v 5)) = true
    let a275 := atomValue h (color (v 3) (v 4) (v 5)) = true
    have c4 : (a1) → (¬ a2) → (a106) → False := sound hp hn he (.packet (v 0) (v 1) (v 2) (v 3) 1 true) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 3 (by decide)⟩)
    have c85 : (¬ a106) → (a119) → (¬ a197) → False := sound hp hn he (.packet (v 1) (v 2) (v 3) (v 4) 2 false) (⟨ord 1 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide)⟩)
    have c118 : (a197) → (¬ a209) → (a275) → False := sound hp hn he (.packet (v 2) (v 3) (v 4) (v 5) 2 true) (⟨ord 2 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    have c124 : (a2) → (a119) → (a275) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 3) (v 4) (v 5)) (⟨ord 0 1 (by decide), ord 1 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (¬ a197) := fun x => c118 x z2 z3
    have u1 : (¬ a2) := fun x => c124 x z1 z3
    have u2 : (¬ a106) := fun x => c4 z0 u1 x
    c85 u2 z1 u0
#print axioms prime27
theorem prime28 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 1) (v 2) = true) → (h (v 1) (v 3) (v 5) = true) → (h (v 2) (v 3) (v 4) = true) → (¬ h (v 2) (v 3) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a106 := atomValue h (color (v 1) (v 2) (v 3)) = true
    let a120 := atomValue h (color (v 1) (v 3) (v 5)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    let a198 := atomValue h (color (v 2) (v 3) (v 5)) = true
    have c93 : (¬ a106) → (a120) → (¬ a198) → False := sound hp hn he (.packet (v 1) (v 2) (v 3) (v 5) 2 false) (⟨ord 1 2 (by decide), ord 2 3 (by decide), ord 3 5 (by decide)⟩)
    have c121 : (a1) → (a106) → (a197) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 2) (v 3) (v 4)) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a106) := Classical.byContradiction (fun x => c93 x z1 z3)
    c121 z0 u0 z2
#print axioms prime28
theorem prime29 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 1) (v 2) = true) → (h (v 1) (v 4) (v 5) = true) → (h (v 2) (v 3) (v 4) = true) → (¬ h (v 2) (v 3) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a106 := atomValue h (color (v 1) (v 2) (v 3)) = true
    let a107 := atomValue h (color (v 1) (v 2) (v 4)) = true
    let a108 := atomValue h (color (v 1) (v 2) (v 5)) = true
    let a131 := atomValue h (color (v 1) (v 4) (v 5)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    let a198 := atomValue h (color (v 2) (v 3) (v 5)) = true
    let a209 := atomValue h (color (v 2) (v 4) (v 5)) = true
    have c91 : (¬ a106) → (a108) → (¬ a198) → False := sound hp hn he (.packet (v 1) (v 2) (v 3) (v 5) 1 false) (⟨ord 1 2 (by decide), ord 2 3 (by decide), ord 3 5 (by decide)⟩)
    have c98 : (a107) → (¬ a108) → (a131) → False := sound hp hn he (.packet (v 1) (v 2) (v 4) (v 5) 0 true) (⟨ord 1 2 (by decide), ord 2 4 (by decide), ord 4 5 (by decide)⟩)
    have c101 : (¬ a107) → (a131) → (¬ a209) → False := sound hp hn he (.packet (v 1) (v 2) (v 4) (v 5) 2 false) (⟨ord 1 2 (by decide), ord 2 4 (by decide), ord 4 5 (by decide)⟩)
    have c114 : (a197) → (¬ a198) → (a209) → False := sound hp hn he (.packet (v 2) (v 3) (v 4) (v 5) 0 true) (⟨ord 2 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    have c121 : (a1) → (a106) → (a197) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 2) (v 3) (v 4)) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (¬ a209) := fun x => c114 z2 z3 x
    have u1 : (¬ a106) := fun x => c121 z0 x z2
    have u2 : (¬ a108) := fun x => c91 u1 x z3
    have u3 : (¬ a107) := fun x => c98 x u2 z1
    c101 u3 z1 u0
#print axioms prime29
theorem prime30 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 1) (v 3) = true) → (¬ h (v 0) (v 2) (v 3) = true) → (h (v 1) (v 2) (v 4) = true) → (h (v 2) (v 4) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a2 := atomValue h (color (v 0) (v 1) (v 3)) = true
    let a15 := atomValue h (color (v 0) (v 2) (v 3)) = true
    let a107 := atomValue h (color (v 1) (v 2) (v 4)) = true
    let a209 := atomValue h (color (v 2) (v 4) (v 5)) = true
    have c1 : (¬ a1) → (a2) → (¬ a15) → False := sound hp hn he (.packet (v 0) (v 1) (v 2) (v 3) 0 false) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 3 (by decide)⟩)
    have c123 : (a1) → (a107) → (a209) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 2) (v 4) (v 5)) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a1) := Classical.byContradiction (fun x => c1 x z0 z1)
    c123 u0 z2 z3
#print axioms prime30
theorem prime31 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 1) (v 3) = true) → (¬ h (v 0) (v 2) (v 3) = true) → (h (v 1) (v 2) (v 4) = true) → (h (v 3) (v 4) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a2 := atomValue h (color (v 0) (v 1) (v 3)) = true
    let a15 := atomValue h (color (v 0) (v 2) (v 3)) = true
    let a16 := atomValue h (color (v 0) (v 2) (v 4)) = true
    let a107 := atomValue h (color (v 1) (v 2) (v 4)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    let a209 := atomValue h (color (v 2) (v 4) (v 5)) = true
    let a275 := atomValue h (color (v 3) (v 4) (v 5)) = true
    have c1 : (¬ a1) → (a2) → (¬ a15) → False := sound hp hn he (.packet (v 0) (v 1) (v 2) (v 3) 0 false) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 3 (by decide)⟩)
    have c14 : (a1) → (¬ a16) → (a107) → False := sound hp hn he (.packet (v 0) (v 1) (v 2) (v 4) 2 true) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 4 (by decide)⟩)
    have c51 : (¬ a15) → (a16) → (¬ a197) → False := sound hp hn he (.packet (v 0) (v 2) (v 3) (v 4) 1 false) (⟨ord 0 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide)⟩)
    have c118 : (a197) → (¬ a209) → (a275) → False := sound hp hn he (.packet (v 2) (v 3) (v 4) (v 5) 2 true) (⟨ord 2 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    have c123 : (a1) → (a107) → (a209) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 2) (v 4) (v 5)) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a1) := Classical.byContradiction (fun x => c1 x z0 z1)
    have u1 : (a16) := Classical.byContradiction (fun x => c14 u0 x z2)
    have u2 : (a197) := Classical.byContradiction (fun x => c51 z1 u1 x)
    have u3 : (a209) := Classical.byContradiction (fun x => c118 u2 x z3)
    c123 u0 z2 u3
#print axioms prime31
theorem prime32 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 1) (v 3) = true) → (¬ h (v 0) (v 2) (v 4) = true) → (h (v 1) (v 3) (v 5) = true) → (¬ h (v 2) (v 4) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a2 := atomValue h (color (v 0) (v 1) (v 3)) = true
    let a16 := atomValue h (color (v 0) (v 2) (v 4)) = true
    let a120 := atomValue h (color (v 1) (v 3) (v 5)) = true
    let a209 := atomValue h (color (v 2) (v 4) (v 5)) = true
    let a577 := atomValue h (auxiliary 3 (v 0) (v 5)) = true
    let a578 := atomValue h (auxiliary 2 (v 0) (v 5)) = true
    have c151 : (a577) → (a578) → False := sound hp hn he (.joined44 (v 0) (v 5)) (ord 0 5 (by decide))
    have c155 : (a2) → (a120) → (¬ a577) → False := sound hp hn he (.end4True (v 0) (v 1) (v 3) (v 5)) (⟨ord 0 1 (by decide), ord 1 3 (by decide), ord 3 5 (by decide)⟩)
    have c162 : (¬ a16) → (¬ a209) → (¬ a578) → False := sound hp hn he (.end4False (v 0) (v 2) (v 4) (v 5)) (⟨ord 0 2 (by decide), ord 2 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a577) := Classical.byContradiction (fun x => c155 z0 z2 x)
    have u1 : (a578) := Classical.byContradiction (fun x => c162 z1 z3 x)
    c151 u0 u1
#print axioms prime32
theorem prime33 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (¬ h (v 0) (v 1) (v 3) = true) → (h (v 0) (v 2) (v 4) = true) → (¬ h (v 1) (v 3) (v 5) = true) → (h (v 2) (v 4) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a2 := atomValue h (color (v 0) (v 1) (v 3)) = true
    let a16 := atomValue h (color (v 0) (v 2) (v 4)) = true
    let a120 := atomValue h (color (v 1) (v 3) (v 5)) = true
    let a209 := atomValue h (color (v 2) (v 4) (v 5)) = true
    let a577 := atomValue h (auxiliary 3 (v 0) (v 5)) = true
    let a578 := atomValue h (auxiliary 2 (v 0) (v 5)) = true
    have c151 : (a577) → (a578) → False := sound hp hn he (.joined44 (v 0) (v 5)) (ord 0 5 (by decide))
    have c156 : (¬ a2) → (¬ a120) → (¬ a578) → False := sound hp hn he (.end4False (v 0) (v 1) (v 3) (v 5)) (⟨ord 0 1 (by decide), ord 1 3 (by decide), ord 3 5 (by decide)⟩)
    have c161 : (a16) → (a209) → (¬ a577) → False := sound hp hn he (.end4True (v 0) (v 2) (v 4) (v 5)) (⟨ord 0 2 (by decide), ord 2 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a578) := Classical.byContradiction (fun x => c156 z0 z2 x)
    have u1 : (a577) := Classical.byContradiction (fun x => c161 z1 z3 x)
    c151 u1 u0
#print axioms prime33
theorem prime34 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (¬ h (v 0) (v 1) (v 3) = true) → (h (v 0) (v 2) (v 5) = true) → (¬ h (v 1) (v 3) (v 4) = true) → (¬ h (v 3) (v 4) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a2 := atomValue h (color (v 0) (v 1) (v 3)) = true
    let a17 := atomValue h (color (v 0) (v 2) (v 5)) = true
    let a119 := atomValue h (color (v 1) (v 3) (v 4)) = true
    let a275 := atomValue h (color (v 3) (v 4) (v 5)) = true
    let a579 := atomValue h (auxiliary 1 (v 0) (v 5)) = true
    let a580 := atomValue h (auxiliary 4 (v 0) (v 5)) = true
    have c152 : (a579) → (a580) → False := sound hp hn he (.joined35 (v 0) (v 5)) (ord 0 5 (by decide))
    have c166 : (a17) → (¬ a579) → False := sound hp hn he (.end3True (v 0) (v 2) (v 5)) (⟨ord 0 2 (by decide), ord 2 5 (by decide)⟩)
    have c171 : (¬ a2) → (¬ a119) → (¬ a275) → (¬ a580) → False := sound hp hn he (.end5False (v 0) (v 1) (v 3) (v 4) (v 5)) (⟨ord 0 1 (by decide), ord 1 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a579) := Classical.byContradiction (fun x => c166 z1 x)
    have u1 : (a580) := Classical.byContradiction (fun x => c171 z0 z2 z3 x)
    c152 u0 u1
#print axioms prime34
theorem prime35 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 1) (v 3) = true) → (¬ h (v 1) (v 2) (v 3) = true) → (h (v 1) (v 2) (v 4) = true) → (h (v 2) (v 4) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a2 := atomValue h (color (v 0) (v 1) (v 3)) = true
    let a106 := atomValue h (color (v 1) (v 2) (v 3)) = true
    let a107 := atomValue h (color (v 1) (v 2) (v 4)) = true
    let a209 := atomValue h (color (v 2) (v 4) (v 5)) = true
    have c3 : (¬ a1) → (a2) → (¬ a106) → False := sound hp hn he (.packet (v 0) (v 1) (v 2) (v 3) 1 false) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 3 (by decide)⟩)
    have c123 : (a1) → (a107) → (a209) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 2) (v 4) (v 5)) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a1) := Classical.byContradiction (fun x => c3 x z0 z1)
    c123 u0 z2 z3
#print axioms prime35
theorem prime36 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 1) (v 3) = true) → (¬ h (v 1) (v 2) (v 3) = true) → (h (v 1) (v 2) (v 4) = true) → (h (v 3) (v 4) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a2 := atomValue h (color (v 0) (v 1) (v 3)) = true
    let a106 := atomValue h (color (v 1) (v 2) (v 3)) = true
    let a107 := atomValue h (color (v 1) (v 2) (v 4)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    let a209 := atomValue h (color (v 2) (v 4) (v 5)) = true
    let a275 := atomValue h (color (v 3) (v 4) (v 5)) = true
    have c3 : (¬ a1) → (a2) → (¬ a106) → False := sound hp hn he (.packet (v 0) (v 1) (v 2) (v 3) 1 false) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 3 (by decide)⟩)
    have c83 : (¬ a106) → (a107) → (¬ a197) → False := sound hp hn he (.packet (v 1) (v 2) (v 3) (v 4) 1 false) (⟨ord 1 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide)⟩)
    have c118 : (a197) → (¬ a209) → (a275) → False := sound hp hn he (.packet (v 2) (v 3) (v 4) (v 5) 2 true) (⟨ord 2 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    have c123 : (a1) → (a107) → (a209) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 2) (v 4) (v 5)) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a1) := Classical.byContradiction (fun x => c3 x z0 z1)
    have u1 : (a197) := Classical.byContradiction (fun x => c83 z1 z2 x)
    have u2 : (a209) := Classical.byContradiction (fun x => c118 u1 x z3)
    c123 u0 z2 u2
#print axioms prime36
theorem prime37 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 1) (v 3) = true) → (h (v 1) (v 2) (v 4) = true) → (h (v 2) (v 3) (v 4) = true) → (h (v 3) (v 4) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a2 := atomValue h (color (v 0) (v 1) (v 3)) = true
    let a107 := atomValue h (color (v 1) (v 2) (v 4)) = true
    let a119 := atomValue h (color (v 1) (v 3) (v 4)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    let a275 := atomValue h (color (v 3) (v 4) (v 5)) = true
    have c88 : (a107) → (¬ a119) → (a197) → False := sound hp hn he (.packet (v 1) (v 2) (v 3) (v 4) 3 true) (⟨ord 1 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide)⟩)
    have c124 : (a2) → (a119) → (a275) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 3) (v 4) (v 5)) (⟨ord 0 1 (by decide), ord 1 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a119) := Classical.byContradiction (fun x => c88 z1 x z2)
    c124 z0 u0 z3
#print axioms prime37
theorem prime38 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 1) (v 3) = true) → (h (v 1) (v 3) (v 4) = true) → (¬ h (v 2) (v 3) (v 4) = true) → (h (v 2) (v 3) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a2 := atomValue h (color (v 0) (v 1) (v 3)) = true
    let a119 := atomValue h (color (v 1) (v 3) (v 4)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    let a198 := atomValue h (color (v 2) (v 3) (v 5)) = true
    let a275 := atomValue h (color (v 3) (v 4) (v 5)) = true
    have c115 : (¬ a197) → (a198) → (¬ a275) → False := sound hp hn he (.packet (v 2) (v 3) (v 4) (v 5) 1 false) (⟨ord 2 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    have c124 : (a2) → (a119) → (a275) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 3) (v 4) (v 5)) (⟨ord 0 1 (by decide), ord 1 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a275) := Classical.byContradiction (fun x => c115 z2 z3 x)
    c124 z0 z1 u0
#print axioms prime38
theorem prime39 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 1) (v 3) = true) → (h (v 1) (v 3) (v 4) = true) → (¬ h (v 2) (v 3) (v 4) = true) → (h (v 2) (v 4) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a2 := atomValue h (color (v 0) (v 1) (v 3)) = true
    let a119 := atomValue h (color (v 1) (v 3) (v 4)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    let a209 := atomValue h (color (v 2) (v 4) (v 5)) = true
    let a275 := atomValue h (color (v 3) (v 4) (v 5)) = true
    have c117 : (¬ a197) → (a209) → (¬ a275) → False := sound hp hn he (.packet (v 2) (v 3) (v 4) (v 5) 2 false) (⟨ord 2 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    have c124 : (a2) → (a119) → (a275) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 3) (v 4) (v 5)) (⟨ord 0 1 (by decide), ord 1 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a275) := Classical.byContradiction (fun x => c117 z2 z3 x)
    c124 z0 z1 u0
#print axioms prime39
theorem prime40 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 1) (v 3) = true) → (h (v 1) (v 3) (v 4) = true) → (¬ h (v 2) (v 3) (v 5) = true) → (h (v 2) (v 4) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a2 := atomValue h (color (v 0) (v 1) (v 3)) = true
    let a119 := atomValue h (color (v 1) (v 3) (v 4)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    let a198 := atomValue h (color (v 2) (v 3) (v 5)) = true
    let a209 := atomValue h (color (v 2) (v 4) (v 5)) = true
    let a275 := atomValue h (color (v 3) (v 4) (v 5)) = true
    have c114 : (a197) → (¬ a198) → (a209) → False := sound hp hn he (.packet (v 2) (v 3) (v 4) (v 5) 0 true) (⟨ord 2 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    have c117 : (¬ a197) → (a209) → (¬ a275) → False := sound hp hn he (.packet (v 2) (v 3) (v 4) (v 5) 2 false) (⟨ord 2 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    have c124 : (a2) → (a119) → (a275) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 3) (v 4) (v 5)) (⟨ord 0 1 (by decide), ord 1 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (¬ a197) := fun x => c114 x z2 z3
    have u1 : (a275) := Classical.byContradiction (fun x => c117 u0 z3 x)
    c124 z0 z1 u1
#print axioms prime40
theorem prime41 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 1) (v 4) = true) → (¬ h (v 0) (v 2) (v 3) = true) → (h (v 1) (v 2) (v 3) = true) → (h (v 3) (v 4) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a3 := atomValue h (color (v 0) (v 1) (v 4)) = true
    let a15 := atomValue h (color (v 0) (v 2) (v 3)) = true
    let a16 := atomValue h (color (v 0) (v 2) (v 4)) = true
    let a106 := atomValue h (color (v 1) (v 2) (v 3)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    let a275 := atomValue h (color (v 3) (v 4) (v 5)) = true
    have c6 : (a1) → (¬ a15) → (a106) → False := sound hp hn he (.packet (v 0) (v 1) (v 2) (v 3) 2 true) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 3 (by decide)⟩)
    have c9 : (¬ a1) → (a3) → (¬ a16) → False := sound hp hn he (.packet (v 0) (v 1) (v 2) (v 4) 0 false) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 4 (by decide)⟩)
    have c51 : (¬ a15) → (a16) → (¬ a197) → False := sound hp hn he (.packet (v 0) (v 2) (v 3) (v 4) 1 false) (⟨ord 0 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide)⟩)
    have c126 : (a106) → (a197) → (a275) → False := sound hp hn he (.noTrue5 (v 1) (v 2) (v 3) (v 4) (v 5)) (⟨ord 1 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (¬ a1) := fun x => c6 x z1 z2
    have u1 : (a16) := Classical.byContradiction (fun x => c9 u0 z0 x)
    have u2 : (a197) := Classical.byContradiction (fun x => c51 z1 u1 x)
    c126 z2 u2 z3
#print axioms prime41
theorem prime42 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 1) (v 4) = true) → (¬ h (v 0) (v 2) (v 3) = true) → (h (v 1) (v 4) (v 5) = true) → (¬ h (v 2) (v 3) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a3 := atomValue h (color (v 0) (v 1) (v 4)) = true
    let a15 := atomValue h (color (v 0) (v 2) (v 3)) = true
    let a131 := atomValue h (color (v 1) (v 4) (v 5)) = true
    let a198 := atomValue h (color (v 2) (v 3) (v 5)) = true
    let a577 := atomValue h (auxiliary 3 (v 0) (v 5)) = true
    let a578 := atomValue h (auxiliary 2 (v 0) (v 5)) = true
    have c151 : (a577) → (a578) → False := sound hp hn he (.joined44 (v 0) (v 5)) (ord 0 5 (by decide))
    have c157 : (a3) → (a131) → (¬ a577) → False := sound hp hn he (.end4True (v 0) (v 1) (v 4) (v 5)) (⟨ord 0 1 (by decide), ord 1 4 (by decide), ord 4 5 (by decide)⟩)
    have c160 : (¬ a15) → (¬ a198) → (¬ a578) → False := sound hp hn he (.end4False (v 0) (v 2) (v 3) (v 5)) (⟨ord 0 2 (by decide), ord 2 3 (by decide), ord 3 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a577) := Classical.byContradiction (fun x => c157 z0 z2 x)
    have u1 : (a578) := Classical.byContradiction (fun x => c160 z1 z3 x)
    c151 u0 u1
#print axioms prime42
theorem prime43 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (¬ h (v 0) (v 1) (v 4) = true) → (h (v 0) (v 2) (v 3) = true) → (¬ h (v 1) (v 4) (v 5) = true) → (h (v 2) (v 3) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a3 := atomValue h (color (v 0) (v 1) (v 4)) = true
    let a15 := atomValue h (color (v 0) (v 2) (v 3)) = true
    let a131 := atomValue h (color (v 1) (v 4) (v 5)) = true
    let a198 := atomValue h (color (v 2) (v 3) (v 5)) = true
    let a577 := atomValue h (auxiliary 3 (v 0) (v 5)) = true
    let a578 := atomValue h (auxiliary 2 (v 0) (v 5)) = true
    have c151 : (a577) → (a578) → False := sound hp hn he (.joined44 (v 0) (v 5)) (ord 0 5 (by decide))
    have c158 : (¬ a3) → (¬ a131) → (¬ a578) → False := sound hp hn he (.end4False (v 0) (v 1) (v 4) (v 5)) (⟨ord 0 1 (by decide), ord 1 4 (by decide), ord 4 5 (by decide)⟩)
    have c159 : (a15) → (a198) → (¬ a577) → False := sound hp hn he (.end4True (v 0) (v 2) (v 3) (v 5)) (⟨ord 0 2 (by decide), ord 2 3 (by decide), ord 3 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a578) := Classical.byContradiction (fun x => c158 z0 z2 x)
    have u1 : (a577) := Classical.byContradiction (fun x => c159 z1 z3 x)
    c151 u1 u0
#print axioms prime43
theorem prime44 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 1) (v 4) = true) → (¬ h (v 0) (v 2) (v 4) = true) → (h (v 1) (v 2) (v 3) = true) → (h (v 2) (v 3) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a3 := atomValue h (color (v 0) (v 1) (v 4)) = true
    let a16 := atomValue h (color (v 0) (v 2) (v 4)) = true
    let a106 := atomValue h (color (v 1) (v 2) (v 3)) = true
    let a198 := atomValue h (color (v 2) (v 3) (v 5)) = true
    have c9 : (¬ a1) → (a3) → (¬ a16) → False := sound hp hn he (.packet (v 0) (v 1) (v 2) (v 4) 0 false) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 4 (by decide)⟩)
    have c122 : (a1) → (a106) → (a198) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 2) (v 3) (v 5)) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 3 (by decide), ord 3 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a1) := Classical.byContradiction (fun x => c9 x z0 z1)
    c122 u0 z2 z3
#print axioms prime44
theorem prime45 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 1) (v 4) = true) → (h (v 1) (v 2) (v 3) = true) → (¬ h (v 1) (v 2) (v 4) = true) → (h (v 2) (v 3) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a3 := atomValue h (color (v 0) (v 1) (v 4)) = true
    let a106 := atomValue h (color (v 1) (v 2) (v 3)) = true
    let a107 := atomValue h (color (v 1) (v 2) (v 4)) = true
    let a198 := atomValue h (color (v 2) (v 3) (v 5)) = true
    have c11 : (¬ a1) → (a3) → (¬ a107) → False := sound hp hn he (.packet (v 0) (v 1) (v 2) (v 4) 1 false) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 4 (by decide)⟩)
    have c122 : (a1) → (a106) → (a198) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 2) (v 3) (v 5)) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 3 (by decide), ord 3 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a1) := Classical.byContradiction (fun x => c11 x z0 z2)
    c122 u0 z1 z3
#print axioms prime45
theorem prime46 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 1) (v 5) = true) → (¬ h (v 0) (v 2) (v 3) = true) → (¬ h (v 2) (v 3) (v 4) = true) → (¬ h (v 3) (v 4) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a4 := atomValue h (color (v 0) (v 1) (v 5)) = true
    let a15 := atomValue h (color (v 0) (v 2) (v 3)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    let a275 := atomValue h (color (v 3) (v 4) (v 5)) = true
    let a579 := atomValue h (auxiliary 1 (v 0) (v 5)) = true
    let a580 := atomValue h (auxiliary 4 (v 0) (v 5)) = true
    have c152 : (a579) → (a580) → False := sound hp hn he (.joined35 (v 0) (v 5)) (ord 0 5 (by decide))
    have c165 : (a4) → (¬ a579) → False := sound hp hn he (.end3True (v 0) (v 1) (v 5)) (⟨ord 0 1 (by decide), ord 1 5 (by decide)⟩)
    have c172 : (¬ a15) → (¬ a197) → (¬ a275) → (¬ a580) → False := sound hp hn he (.end5False (v 0) (v 2) (v 3) (v 4) (v 5)) (⟨ord 0 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a579) := Classical.byContradiction (fun x => c165 z0 x)
    have u1 : (a580) := Classical.byContradiction (fun x => c172 z1 z2 z3 x)
    c152 u0 u1
#print axioms prime46
theorem prime47 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 1) (v 5) = true) → (¬ h (v 0) (v 2) (v 5) = true) → (h (v 1) (v 2) (v 3) = true) → (h (v 2) (v 3) (v 4) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a4 := atomValue h (color (v 0) (v 1) (v 5)) = true
    let a17 := atomValue h (color (v 0) (v 2) (v 5)) = true
    let a106 := atomValue h (color (v 1) (v 2) (v 3)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    have c17 : (¬ a1) → (a4) → (¬ a17) → False := sound hp hn he (.packet (v 0) (v 1) (v 2) (v 5) 0 false) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 5 (by decide)⟩)
    have c121 : (a1) → (a106) → (a197) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 2) (v 3) (v 4)) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a1) := Classical.byContradiction (fun x => c17 x z0 z1)
    c121 u0 z2 z3
#print axioms prime47
theorem prime48 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 1) (v 5) = true) → (¬ h (v 0) (v 3) (v 4) = true) → (h (v 1) (v 2) (v 3) = true) → (h (v 2) (v 3) (v 4) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a2 := atomValue h (color (v 0) (v 1) (v 3)) = true
    let a4 := atomValue h (color (v 0) (v 1) (v 5)) = true
    let a15 := atomValue h (color (v 0) (v 2) (v 3)) = true
    let a28 := atomValue h (color (v 0) (v 3) (v 4)) = true
    let a29 := atomValue h (color (v 0) (v 3) (v 5)) = true
    let a106 := atomValue h (color (v 1) (v 2) (v 3)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    let a275 := atomValue h (color (v 3) (v 4) (v 5)) = true
    have c1 : (¬ a1) → (a2) → (¬ a15) → False := sound hp hn he (.packet (v 0) (v 1) (v 2) (v 3) 0 false) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 3 (by decide)⟩)
    have c33 : (¬ a2) → (a4) → (¬ a29) → False := sound hp hn he (.packet (v 0) (v 1) (v 3) (v 5) 0 false) (⟨ord 0 1 (by decide), ord 1 3 (by decide), ord 3 5 (by decide)⟩)
    have c54 : (a15) → (¬ a28) → (a197) → False := sound hp hn he (.packet (v 0) (v 2) (v 3) (v 4) 2 true) (⟨ord 0 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide)⟩)
    have c75 : (¬ a28) → (a29) → (¬ a275) → False := sound hp hn he (.packet (v 0) (v 3) (v 4) (v 5) 1 false) (⟨ord 0 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    have c121 : (a1) → (a106) → (a197) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 2) (v 3) (v 4)) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide)⟩)
    have c126 : (a106) → (a197) → (a275) → False := sound hp hn he (.noTrue5 (v 1) (v 2) (v 3) (v 4) (v 5)) (⟨ord 1 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (¬ a15) := fun x => c54 x z1 z3
    have u1 : (¬ a1) := fun x => c121 x z2 z3
    have u2 : (¬ a275) := fun x => c126 z2 z3 x
    have u3 : (¬ a2) := fun x => c1 u1 x u0
    have u4 : (a29) := Classical.byContradiction (fun x => c33 u3 z0 x)
    c75 z1 u4 u2
#print axioms prime48
theorem prime49 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 1) (v 5) = true) → (h (v 1) (v 2) (v 3) = true) → (¬ h (v 1) (v 2) (v 5) = true) → (h (v 2) (v 3) (v 4) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a4 := atomValue h (color (v 0) (v 1) (v 5)) = true
    let a106 := atomValue h (color (v 1) (v 2) (v 3)) = true
    let a108 := atomValue h (color (v 1) (v 2) (v 5)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    have c19 : (¬ a1) → (a4) → (¬ a108) → False := sound hp hn he (.packet (v 0) (v 1) (v 2) (v 5) 1 false) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 5 (by decide)⟩)
    have c121 : (a1) → (a106) → (a197) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 2) (v 3) (v 4)) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a1) := Classical.byContradiction (fun x => c19 x z0 z2)
    c121 u0 z1 z3
#print axioms prime49
theorem prime50 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (¬ h (v 0) (v 2) (v 3) = true) → (h (v 0) (v 2) (v 4) = true) → (h (v 1) (v 2) (v 3) = true) → (h (v 3) (v 4) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a15 := atomValue h (color (v 0) (v 2) (v 3)) = true
    let a16 := atomValue h (color (v 0) (v 2) (v 4)) = true
    let a106 := atomValue h (color (v 1) (v 2) (v 3)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    let a275 := atomValue h (color (v 3) (v 4) (v 5)) = true
    have c51 : (¬ a15) → (a16) → (¬ a197) → False := sound hp hn he (.packet (v 0) (v 2) (v 3) (v 4) 1 false) (⟨ord 0 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide)⟩)
    have c126 : (a106) → (a197) → (a275) → False := sound hp hn he (.noTrue5 (v 1) (v 2) (v 3) (v 4) (v 5)) (⟨ord 1 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a197) := Classical.byContradiction (fun x => c51 z0 z1 x)
    c126 z2 u0 z3
#print axioms prime50
theorem prime51 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (¬ h (v 0) (v 2) (v 3) = true) → (h (v 0) (v 3) (v 4) = true) → (h (v 1) (v 2) (v 3) = true) → (h (v 3) (v 4) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a15 := atomValue h (color (v 0) (v 2) (v 3)) = true
    let a28 := atomValue h (color (v 0) (v 3) (v 4)) = true
    let a106 := atomValue h (color (v 1) (v 2) (v 3)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    let a275 := atomValue h (color (v 3) (v 4) (v 5)) = true
    have c53 : (¬ a15) → (a28) → (¬ a197) → False := sound hp hn he (.packet (v 0) (v 2) (v 3) (v 4) 2 false) (⟨ord 0 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide)⟩)
    have c126 : (a106) → (a197) → (a275) → False := sound hp hn he (.noTrue5 (v 1) (v 2) (v 3) (v 4) (v 5)) (⟨ord 1 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a197) := Classical.byContradiction (fun x => c53 z0 z1 x)
    c126 z2 u0 z3
#print axioms prime51
theorem prime52 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 2) (v 3) = true) → (¬ h (v 1) (v 2) (v 3) = true) → (h (v 1) (v 2) (v 4) = true) → (h (v 2) (v 4) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a15 := atomValue h (color (v 0) (v 2) (v 3)) = true
    let a106 := atomValue h (color (v 1) (v 2) (v 3)) = true
    let a107 := atomValue h (color (v 1) (v 2) (v 4)) = true
    let a209 := atomValue h (color (v 2) (v 4) (v 5)) = true
    have c5 : (¬ a1) → (a15) → (¬ a106) → False := sound hp hn he (.packet (v 0) (v 1) (v 2) (v 3) 2 false) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 3 (by decide)⟩)
    have c123 : (a1) → (a107) → (a209) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 2) (v 4) (v 5)) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a1) := Classical.byContradiction (fun x => c5 x z0 z1)
    c123 u0 z2 z3
#print axioms prime52
theorem prime53 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 2) (v 3) = true) → (¬ h (v 1) (v 2) (v 3) = true) → (h (v 1) (v 2) (v 4) = true) → (h (v 3) (v 4) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a15 := atomValue h (color (v 0) (v 2) (v 3)) = true
    let a106 := atomValue h (color (v 1) (v 2) (v 3)) = true
    let a107 := atomValue h (color (v 1) (v 2) (v 4)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    let a209 := atomValue h (color (v 2) (v 4) (v 5)) = true
    let a275 := atomValue h (color (v 3) (v 4) (v 5)) = true
    have c5 : (¬ a1) → (a15) → (¬ a106) → False := sound hp hn he (.packet (v 0) (v 1) (v 2) (v 3) 2 false) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 3 (by decide)⟩)
    have c83 : (¬ a106) → (a107) → (¬ a197) → False := sound hp hn he (.packet (v 1) (v 2) (v 3) (v 4) 1 false) (⟨ord 1 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide)⟩)
    have c118 : (a197) → (¬ a209) → (a275) → False := sound hp hn he (.packet (v 2) (v 3) (v 4) (v 5) 2 true) (⟨ord 2 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    have c123 : (a1) → (a107) → (a209) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 2) (v 4) (v 5)) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a1) := Classical.byContradiction (fun x => c5 x z0 z1)
    have u1 : (a197) := Classical.byContradiction (fun x => c83 z1 z2 x)
    have u2 : (a209) := Classical.byContradiction (fun x => c118 u1 x z3)
    c123 u0 z2 u2
#print axioms prime53
theorem prime54 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 2) (v 3) = true) → (¬ h (v 1) (v 2) (v 3) = true) → (h (v 1) (v 3) (v 4) = true) → (h (v 3) (v 4) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a2 := atomValue h (color (v 0) (v 1) (v 3)) = true
    let a15 := atomValue h (color (v 0) (v 2) (v 3)) = true
    let a106 := atomValue h (color (v 1) (v 2) (v 3)) = true
    let a119 := atomValue h (color (v 1) (v 3) (v 4)) = true
    let a275 := atomValue h (color (v 3) (v 4) (v 5)) = true
    have c7 : (¬ a2) → (a15) → (¬ a106) → False := sound hp hn he (.packet (v 0) (v 1) (v 2) (v 3) 3 false) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 3 (by decide)⟩)
    have c124 : (a2) → (a119) → (a275) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 3) (v 4) (v 5)) (⟨ord 0 1 (by decide), ord 1 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a2) := Classical.byContradiction (fun x => c7 x z0 z1)
    c124 u0 z2 z3
#print axioms prime54
theorem prime55 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 2) (v 3) = true) → (¬ h (v 1) (v 2) (v 4) = true) → (h (v 1) (v 3) (v 4) = true) → (h (v 3) (v 4) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a15 := atomValue h (color (v 0) (v 2) (v 3)) = true
    let a106 := atomValue h (color (v 1) (v 2) (v 3)) = true
    let a107 := atomValue h (color (v 1) (v 2) (v 4)) = true
    let a119 := atomValue h (color (v 1) (v 3) (v 4)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    let a275 := atomValue h (color (v 3) (v 4) (v 5)) = true
    have c82 : (a106) → (¬ a107) → (a119) → False := sound hp hn he (.packet (v 1) (v 2) (v 3) (v 4) 0 true) (⟨ord 1 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide)⟩)
    have c85 : (¬ a106) → (a119) → (¬ a197) → False := sound hp hn he (.packet (v 1) (v 2) (v 3) (v 4) 2 false) (⟨ord 1 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide)⟩)
    have c125 : (a15) → (a197) → (a275) → False := sound hp hn he (.noTrue5 (v 0) (v 2) (v 3) (v 4) (v 5)) (⟨ord 0 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (¬ a106) := fun x => c82 x z1 z2
    have u1 : (a197) := Classical.byContradiction (fun x => c85 u0 z2 x)
    c125 z0 u1 z3
#print axioms prime55
theorem prime56 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 2) (v 3) = true) → (h (v 1) (v 2) (v 5) = true) → (¬ h (v 1) (v 3) (v 4) = true) → (h (v 2) (v 3) (v 4) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a15 := atomValue h (color (v 0) (v 2) (v 3)) = true
    let a106 := atomValue h (color (v 1) (v 2) (v 3)) = true
    let a108 := atomValue h (color (v 1) (v 2) (v 5)) = true
    let a119 := atomValue h (color (v 1) (v 3) (v 4)) = true
    let a120 := atomValue h (color (v 1) (v 3) (v 5)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    let a275 := atomValue h (color (v 3) (v 4) (v 5)) = true
    have c86 : (a106) → (¬ a119) → (a197) → False := sound hp hn he (.packet (v 1) (v 2) (v 3) (v 4) 2 true) (⟨ord 1 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide)⟩)
    have c89 : (¬ a106) → (a108) → (¬ a120) → False := sound hp hn he (.packet (v 1) (v 2) (v 3) (v 5) 0 false) (⟨ord 1 2 (by decide), ord 2 3 (by decide), ord 3 5 (by decide)⟩)
    have c107 : (¬ a119) → (a120) → (¬ a275) → False := sound hp hn he (.packet (v 1) (v 3) (v 4) (v 5) 1 false) (⟨ord 1 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    have c125 : (a15) → (a197) → (a275) → False := sound hp hn he (.noTrue5 (v 0) (v 2) (v 3) (v 4) (v 5)) (⟨ord 0 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (¬ a106) := fun x => c86 x z2 z3
    have u1 : (a120) := Classical.byContradiction (fun x => c89 u0 z1 x)
    have u2 : (a275) := Classical.byContradiction (fun x => c107 z2 u1 x)
    c125 z0 z3 u2
#print axioms prime56
theorem prime57 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 2) (v 3) = true) → (¬ h (v 1) (v 2) (v 5) = true) → (h (v 1) (v 3) (v 4) = true) → (h (v 3) (v 4) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a2 := atomValue h (color (v 0) (v 1) (v 3)) = true
    let a15 := atomValue h (color (v 0) (v 2) (v 3)) = true
    let a106 := atomValue h (color (v 1) (v 2) (v 3)) = true
    let a108 := atomValue h (color (v 1) (v 2) (v 5)) = true
    let a119 := atomValue h (color (v 1) (v 3) (v 4)) = true
    let a120 := atomValue h (color (v 1) (v 3) (v 5)) = true
    let a275 := atomValue h (color (v 3) (v 4) (v 5)) = true
    have c2 : (a1) → (¬ a2) → (a15) → False := sound hp hn he (.packet (v 0) (v 1) (v 2) (v 3) 0 true) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 3 (by decide)⟩)
    have c5 : (¬ a1) → (a15) → (¬ a106) → False := sound hp hn he (.packet (v 0) (v 1) (v 2) (v 3) 2 false) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 3 (by decide)⟩)
    have c90 : (a106) → (¬ a108) → (a120) → False := sound hp hn he (.packet (v 1) (v 2) (v 3) (v 5) 0 true) (⟨ord 1 2 (by decide), ord 2 3 (by decide), ord 3 5 (by decide)⟩)
    have c108 : (a119) → (¬ a120) → (a275) → False := sound hp hn he (.packet (v 1) (v 3) (v 4) (v 5) 1 true) (⟨ord 1 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    have c124 : (a2) → (a119) → (a275) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 3) (v 4) (v 5)) (⟨ord 0 1 (by decide), ord 1 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a120) := Classical.byContradiction (fun x => c108 z2 x z3)
    have u1 : (¬ a2) := fun x => c124 x z2 z3
    have u2 : (¬ a1) := fun x => c2 x u1 z0
    have u3 : (a106) := Classical.byContradiction (fun x => c5 u2 z0 x)
    c90 u3 z1 u0
#print axioms prime57
theorem prime58 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 2) (v 3) = true) → (¬ h (v 1) (v 3) (v 4) = true) → (h (v 1) (v 3) (v 5) = true) → (h (v 2) (v 3) (v 4) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a15 := atomValue h (color (v 0) (v 2) (v 3)) = true
    let a119 := atomValue h (color (v 1) (v 3) (v 4)) = true
    let a120 := atomValue h (color (v 1) (v 3) (v 5)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    let a275 := atomValue h (color (v 3) (v 4) (v 5)) = true
    have c107 : (¬ a119) → (a120) → (¬ a275) → False := sound hp hn he (.packet (v 1) (v 3) (v 4) (v 5) 1 false) (⟨ord 1 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    have c125 : (a15) → (a197) → (a275) → False := sound hp hn he (.noTrue5 (v 0) (v 2) (v 3) (v 4) (v 5)) (⟨ord 0 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a275) := Classical.byContradiction (fun x => c107 z1 z2 x)
    c125 z0 z3 u0
#print axioms prime58
theorem prime59 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 2) (v 3) = true) → (¬ h (v 1) (v 3) (v 4) = true) → (h (v 1) (v 4) (v 5) = true) → (h (v 2) (v 3) (v 4) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a15 := atomValue h (color (v 0) (v 2) (v 3)) = true
    let a119 := atomValue h (color (v 1) (v 3) (v 4)) = true
    let a131 := atomValue h (color (v 1) (v 4) (v 5)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    let a275 := atomValue h (color (v 3) (v 4) (v 5)) = true
    have c109 : (¬ a119) → (a131) → (¬ a275) → False := sound hp hn he (.packet (v 1) (v 3) (v 4) (v 5) 2 false) (⟨ord 1 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    have c125 : (a15) → (a197) → (a275) → False := sound hp hn he (.noTrue5 (v 0) (v 2) (v 3) (v 4) (v 5)) (⟨ord 0 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a275) := Classical.byContradiction (fun x => c109 z1 z2 x)
    c125 z0 z3 u0
#print axioms prime59
theorem prime60 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 2) (v 3) = true) → (¬ h (v 1) (v 3) (v 5) = true) → (h (v 1) (v 4) (v 5) = true) → (h (v 2) (v 3) (v 4) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a15 := atomValue h (color (v 0) (v 2) (v 3)) = true
    let a119 := atomValue h (color (v 1) (v 3) (v 4)) = true
    let a120 := atomValue h (color (v 1) (v 3) (v 5)) = true
    let a131 := atomValue h (color (v 1) (v 4) (v 5)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    let a275 := atomValue h (color (v 3) (v 4) (v 5)) = true
    have c106 : (a119) → (¬ a120) → (a131) → False := sound hp hn he (.packet (v 1) (v 3) (v 4) (v 5) 0 true) (⟨ord 1 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    have c109 : (¬ a119) → (a131) → (¬ a275) → False := sound hp hn he (.packet (v 1) (v 3) (v 4) (v 5) 2 false) (⟨ord 1 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    have c125 : (a15) → (a197) → (a275) → False := sound hp hn he (.noTrue5 (v 0) (v 2) (v 3) (v 4) (v 5)) (⟨ord 0 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (¬ a119) := fun x => c106 x z1 z2
    have u1 : (a275) := Classical.byContradiction (fun x => c109 u0 z2 x)
    c125 z0 z3 u1
#print axioms prime60
theorem prime61 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (¬ h (v 0) (v 2) (v 4) = true) → (h (v 0) (v 3) (v 4) = true) → (h (v 1) (v 2) (v 3) = true) → (h (v 3) (v 4) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a15 := atomValue h (color (v 0) (v 2) (v 3)) = true
    let a16 := atomValue h (color (v 0) (v 2) (v 4)) = true
    let a28 := atomValue h (color (v 0) (v 3) (v 4)) = true
    let a106 := atomValue h (color (v 1) (v 2) (v 3)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    let a275 := atomValue h (color (v 3) (v 4) (v 5)) = true
    have c50 : (a15) → (¬ a16) → (a28) → False := sound hp hn he (.packet (v 0) (v 2) (v 3) (v 4) 0 true) (⟨ord 0 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide)⟩)
    have c53 : (¬ a15) → (a28) → (¬ a197) → False := sound hp hn he (.packet (v 0) (v 2) (v 3) (v 4) 2 false) (⟨ord 0 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide)⟩)
    have c126 : (a106) → (a197) → (a275) → False := sound hp hn he (.noTrue5 (v 1) (v 2) (v 3) (v 4) (v 5)) (⟨ord 1 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (¬ a15) := fun x => c50 x z0 z1
    have u1 : (a197) := Classical.byContradiction (fun x => c53 u0 z1 x)
    c126 z2 u1 z3
#print axioms prime61
theorem prime62 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 2) (v 4) = true) → (h (v 1) (v 2) (v 3) = true) → (¬ h (v 1) (v 2) (v 4) = true) → (h (v 2) (v 3) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a16 := atomValue h (color (v 0) (v 2) (v 4)) = true
    let a106 := atomValue h (color (v 1) (v 2) (v 3)) = true
    let a107 := atomValue h (color (v 1) (v 2) (v 4)) = true
    let a198 := atomValue h (color (v 2) (v 3) (v 5)) = true
    have c13 : (¬ a1) → (a16) → (¬ a107) → False := sound hp hn he (.packet (v 0) (v 1) (v 2) (v 4) 2 false) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 4 (by decide)⟩)
    have c122 : (a1) → (a106) → (a198) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 2) (v 3) (v 5)) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 3 (by decide), ord 3 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a1) := Classical.byContradiction (fun x => c13 x z0 z2)
    c122 u0 z1 z3
#print axioms prime62
theorem prime63 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 2) (v 5) = true) → (¬ h (v 0) (v 3) (v 4) = true) → (h (v 1) (v 2) (v 3) = true) → (h (v 2) (v 3) (v 4) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a15 := atomValue h (color (v 0) (v 2) (v 3)) = true
    let a17 := atomValue h (color (v 0) (v 2) (v 5)) = true
    let a28 := atomValue h (color (v 0) (v 3) (v 4)) = true
    let a29 := atomValue h (color (v 0) (v 3) (v 5)) = true
    let a106 := atomValue h (color (v 1) (v 2) (v 3)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    let a275 := atomValue h (color (v 3) (v 4) (v 5)) = true
    have c54 : (a15) → (¬ a28) → (a197) → False := sound hp hn he (.packet (v 0) (v 2) (v 3) (v 4) 2 true) (⟨ord 0 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide)⟩)
    have c57 : (¬ a15) → (a17) → (¬ a29) → False := sound hp hn he (.packet (v 0) (v 2) (v 3) (v 5) 0 false) (⟨ord 0 2 (by decide), ord 2 3 (by decide), ord 3 5 (by decide)⟩)
    have c75 : (¬ a28) → (a29) → (¬ a275) → False := sound hp hn he (.packet (v 0) (v 3) (v 4) (v 5) 1 false) (⟨ord 0 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    have c126 : (a106) → (a197) → (a275) → False := sound hp hn he (.noTrue5 (v 1) (v 2) (v 3) (v 4) (v 5)) (⟨ord 1 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (¬ a15) := fun x => c54 x z1 z3
    have u1 : (a29) := Classical.byContradiction (fun x => c57 u0 z0 x)
    have u2 : (a275) := Classical.byContradiction (fun x => c75 z1 u1 x)
    c126 z2 z3 u2
#print axioms prime63
theorem prime64 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (¬ h (v 0) (v 2) (v 5) = true) → (h (v 0) (v 3) (v 4) = true) → (h (v 1) (v 2) (v 3) = true) → (h (v 3) (v 4) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a15 := atomValue h (color (v 0) (v 2) (v 3)) = true
    let a17 := atomValue h (color (v 0) (v 2) (v 5)) = true
    let a28 := atomValue h (color (v 0) (v 3) (v 4)) = true
    let a29 := atomValue h (color (v 0) (v 3) (v 5)) = true
    let a106 := atomValue h (color (v 1) (v 2) (v 3)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    let a275 := atomValue h (color (v 3) (v 4) (v 5)) = true
    have c53 : (¬ a15) → (a28) → (¬ a197) → False := sound hp hn he (.packet (v 0) (v 2) (v 3) (v 4) 2 false) (⟨ord 0 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide)⟩)
    have c58 : (a15) → (¬ a17) → (a29) → False := sound hp hn he (.packet (v 0) (v 2) (v 3) (v 5) 0 true) (⟨ord 0 2 (by decide), ord 2 3 (by decide), ord 3 5 (by decide)⟩)
    have c76 : (a28) → (¬ a29) → (a275) → False := sound hp hn he (.packet (v 0) (v 3) (v 4) (v 5) 1 true) (⟨ord 0 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    have c126 : (a106) → (a197) → (a275) → False := sound hp hn he (.noTrue5 (v 1) (v 2) (v 3) (v 4) (v 5)) (⟨ord 1 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a29) := Classical.byContradiction (fun x => c76 z1 x z3)
    have u1 : (¬ a197) := fun x => c126 z2 x z3
    have u2 : (a15) := Classical.byContradiction (fun x => c53 x z1 u1)
    c58 u2 z0 u0
#print axioms prime64
theorem prime65 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 2) (v 5) = true) → (h (v 1) (v 2) (v 3) = true) → (¬ h (v 1) (v 2) (v 5) = true) → (h (v 2) (v 3) (v 4) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a17 := atomValue h (color (v 0) (v 2) (v 5)) = true
    let a106 := atomValue h (color (v 1) (v 2) (v 3)) = true
    let a108 := atomValue h (color (v 1) (v 2) (v 5)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    have c21 : (¬ a1) → (a17) → (¬ a108) → False := sound hp hn he (.packet (v 0) (v 1) (v 2) (v 5) 2 false) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 5 (by decide)⟩)
    have c121 : (a1) → (a106) → (a197) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 2) (v 3) (v 4)) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a1) := Classical.byContradiction (fun x => c21 x z0 z2)
    c121 u0 z1 z3
#print axioms prime65
theorem prime66 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (¬ h (v 0) (v 3) (v 4) = true) → (h (v 0) (v 3) (v 5) = true) → (h (v 1) (v 2) (v 3) = true) → (h (v 2) (v 3) (v 4) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a28 := atomValue h (color (v 0) (v 3) (v 4)) = true
    let a29 := atomValue h (color (v 0) (v 3) (v 5)) = true
    let a106 := atomValue h (color (v 1) (v 2) (v 3)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    let a275 := atomValue h (color (v 3) (v 4) (v 5)) = true
    have c75 : (¬ a28) → (a29) → (¬ a275) → False := sound hp hn he (.packet (v 0) (v 3) (v 4) (v 5) 1 false) (⟨ord 0 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    have c126 : (a106) → (a197) → (a275) → False := sound hp hn he (.noTrue5 (v 1) (v 2) (v 3) (v 4) (v 5)) (⟨ord 1 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a275) := Classical.byContradiction (fun x => c75 z0 z1 x)
    c126 z2 z3 u0
#print axioms prime66
theorem prime67 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (¬ h (v 0) (v 3) (v 4) = true) → (h (v 0) (v 4) (v 5) = true) → (h (v 1) (v 2) (v 3) = true) → (h (v 2) (v 3) (v 4) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a28 := atomValue h (color (v 0) (v 3) (v 4)) = true
    let a40 := atomValue h (color (v 0) (v 4) (v 5)) = true
    let a106 := atomValue h (color (v 1) (v 2) (v 3)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    let a275 := atomValue h (color (v 3) (v 4) (v 5)) = true
    have c77 : (¬ a28) → (a40) → (¬ a275) → False := sound hp hn he (.packet (v 0) (v 3) (v 4) (v 5) 2 false) (⟨ord 0 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    have c126 : (a106) → (a197) → (a275) → False := sound hp hn he (.noTrue5 (v 1) (v 2) (v 3) (v 4) (v 5)) (⟨ord 1 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a275) := Classical.byContradiction (fun x => c77 z0 z1 x)
    c126 z2 z3 u0
#print axioms prime67
theorem prime68 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 3) (v 4) = true) → (h (v 1) (v 2) (v 3) = true) → (¬ h (v 1) (v 2) (v 4) = true) → (h (v 2) (v 3) (v 5) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a2 := atomValue h (color (v 0) (v 1) (v 3)) = true
    let a3 := atomValue h (color (v 0) (v 1) (v 4)) = true
    let a28 := atomValue h (color (v 0) (v 3) (v 4)) = true
    let a106 := atomValue h (color (v 1) (v 2) (v 3)) = true
    let a107 := atomValue h (color (v 1) (v 2) (v 4)) = true
    let a119 := atomValue h (color (v 1) (v 3) (v 4)) = true
    let a198 := atomValue h (color (v 2) (v 3) (v 5)) = true
    have c11 : (¬ a1) → (a3) → (¬ a107) → False := sound hp hn he (.packet (v 0) (v 1) (v 2) (v 4) 1 false) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 4 (by decide)⟩)
    have c26 : (a2) → (¬ a3) → (a28) → False := sound hp hn he (.packet (v 0) (v 1) (v 3) (v 4) 0 true) (⟨ord 0 1 (by decide), ord 1 3 (by decide), ord 3 4 (by decide)⟩)
    have c29 : (¬ a2) → (a28) → (¬ a119) → False := sound hp hn he (.packet (v 0) (v 1) (v 3) (v 4) 2 false) (⟨ord 0 1 (by decide), ord 1 3 (by decide), ord 3 4 (by decide)⟩)
    have c82 : (a106) → (¬ a107) → (a119) → False := sound hp hn he (.packet (v 1) (v 2) (v 3) (v 4) 0 true) (⟨ord 1 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide)⟩)
    have c122 : (a1) → (a106) → (a198) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 2) (v 3) (v 5)) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 3 (by decide), ord 3 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (¬ a119) := fun x => c82 z1 z2 x
    have u1 : (¬ a1) := fun x => c122 x z1 z3
    have u2 : (¬ a3) := fun x => c11 u1 x z2
    have u3 : (¬ a2) := fun x => c26 x u2 z0
    c29 u3 z0 u0
#print axioms prime68
theorem prime69 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (¬ h (v 0) (v 3) (v 5) = true) → (h (v 0) (v 4) (v 5) = true) → (h (v 1) (v 2) (v 3) = true) → (h (v 2) (v 3) (v 4) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a28 := atomValue h (color (v 0) (v 3) (v 4)) = true
    let a29 := atomValue h (color (v 0) (v 3) (v 5)) = true
    let a40 := atomValue h (color (v 0) (v 4) (v 5)) = true
    let a106 := atomValue h (color (v 1) (v 2) (v 3)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    let a275 := atomValue h (color (v 3) (v 4) (v 5)) = true
    have c74 : (a28) → (¬ a29) → (a40) → False := sound hp hn he (.packet (v 0) (v 3) (v 4) (v 5) 0 true) (⟨ord 0 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    have c77 : (¬ a28) → (a40) → (¬ a275) → False := sound hp hn he (.packet (v 0) (v 3) (v 4) (v 5) 2 false) (⟨ord 0 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    have c126 : (a106) → (a197) → (a275) → False := sound hp hn he (.noTrue5 (v 1) (v 2) (v 3) (v 4) (v 5)) (⟨ord 1 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide), ord 4 5 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (¬ a28) := fun x => c74 x z0 z1
    have u1 : (a275) := Classical.byContradiction (fun x => c77 u0 z1 x)
    c126 z2 z3 u1
#print axioms prime69
theorem prime70 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 3) (v 5) = true) → (h (v 1) (v 2) (v 3) = true) → (¬ h (v 1) (v 2) (v 5) = true) → (h (v 2) (v 3) (v 4) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a2 := atomValue h (color (v 0) (v 1) (v 3)) = true
    let a4 := atomValue h (color (v 0) (v 1) (v 5)) = true
    let a29 := atomValue h (color (v 0) (v 3) (v 5)) = true
    let a106 := atomValue h (color (v 1) (v 2) (v 3)) = true
    let a108 := atomValue h (color (v 1) (v 2) (v 5)) = true
    let a120 := atomValue h (color (v 1) (v 3) (v 5)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    have c19 : (¬ a1) → (a4) → (¬ a108) → False := sound hp hn he (.packet (v 0) (v 1) (v 2) (v 5) 1 false) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 5 (by decide)⟩)
    have c34 : (a2) → (¬ a4) → (a29) → False := sound hp hn he (.packet (v 0) (v 1) (v 3) (v 5) 0 true) (⟨ord 0 1 (by decide), ord 1 3 (by decide), ord 3 5 (by decide)⟩)
    have c37 : (¬ a2) → (a29) → (¬ a120) → False := sound hp hn he (.packet (v 0) (v 1) (v 3) (v 5) 2 false) (⟨ord 0 1 (by decide), ord 1 3 (by decide), ord 3 5 (by decide)⟩)
    have c90 : (a106) → (¬ a108) → (a120) → False := sound hp hn he (.packet (v 1) (v 2) (v 3) (v 5) 0 true) (⟨ord 1 2 (by decide), ord 2 3 (by decide), ord 3 5 (by decide)⟩)
    have c121 : (a1) → (a106) → (a197) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 2) (v 3) (v 4)) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (¬ a120) := fun x => c90 z1 z2 x
    have u1 : (¬ a1) := fun x => c121 x z1 z3
    have u2 : (¬ a4) := fun x => c19 u1 x z2
    have u3 : (¬ a2) := fun x => c34 x u2 z0
    c37 u3 z0 u0
#print axioms prime70
theorem prime71 (v : Fin 6 → W40Coloring.Point) (ord : ∀ i j, i < j → v i < v j)
    (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) :
    (h (v 0) (v 4) (v 5) = true) → (h (v 1) (v 2) (v 3) = true) → (¬ h (v 1) (v 2) (v 5) = true) → (h (v 2) (v 3) (v 4) = true) → False := by
  have he : UnitsHold h [] := by intro u hu; cases hu
  exact
    let a1 := atomValue h (color (v 0) (v 1) (v 2)) = true
    let a3 := atomValue h (color (v 0) (v 1) (v 4)) = true
    let a4 := atomValue h (color (v 0) (v 1) (v 5)) = true
    let a40 := atomValue h (color (v 0) (v 4) (v 5)) = true
    let a106 := atomValue h (color (v 1) (v 2) (v 3)) = true
    let a107 := atomValue h (color (v 1) (v 2) (v 4)) = true
    let a108 := atomValue h (color (v 1) (v 2) (v 5)) = true
    let a131 := atomValue h (color (v 1) (v 4) (v 5)) = true
    let a197 := atomValue h (color (v 2) (v 3) (v 4)) = true
    have c19 : (¬ a1) → (a4) → (¬ a108) → False := sound hp hn he (.packet (v 0) (v 1) (v 2) (v 5) 1 false) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 5 (by decide)⟩)
    have c42 : (a3) → (¬ a4) → (a40) → False := sound hp hn he (.packet (v 0) (v 1) (v 4) (v 5) 0 true) (⟨ord 0 1 (by decide), ord 1 4 (by decide), ord 4 5 (by decide)⟩)
    have c45 : (¬ a3) → (a40) → (¬ a131) → False := sound hp hn he (.packet (v 0) (v 1) (v 4) (v 5) 2 false) (⟨ord 0 1 (by decide), ord 1 4 (by decide), ord 4 5 (by decide)⟩)
    have c84 : (a106) → (¬ a107) → (a197) → False := sound hp hn he (.packet (v 1) (v 2) (v 3) (v 4) 1 true) (⟨ord 1 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide)⟩)
    have c98 : (a107) → (¬ a108) → (a131) → False := sound hp hn he (.packet (v 1) (v 2) (v 4) (v 5) 0 true) (⟨ord 1 2 (by decide), ord 2 4 (by decide), ord 4 5 (by decide)⟩)
    have c121 : (a1) → (a106) → (a197) → False := sound hp hn he (.noTrue5 (v 0) (v 1) (v 2) (v 3) (v 4)) (⟨ord 0 1 (by decide), ord 1 2 (by decide), ord 2 3 (by decide), ord 3 4 (by decide)⟩)
    fun z0 z1 z2 z3 =>
    have u0 : (a107) := Classical.byContradiction (fun x => c84 z1 x z3)
    have u1 : (¬ a131) := fun x => c98 u0 z2 x
    have u2 : (¬ a1) := fun x => c121 x z1 z3
    have u3 : (¬ a4) := fun x => c19 u2 x z2
    have u4 : (¬ a3) := fun x => c42 x u3 z0
    c45 u4 z0 u1
#print axioms prime71
end W40SixPrime
