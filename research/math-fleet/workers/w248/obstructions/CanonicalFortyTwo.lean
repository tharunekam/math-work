import Std

namespace CayleyGrowth.CanonicalFortyTwo

/-- Ordinary coordinates of an element of C₆ × SL₂(𝔽₇). -/
structure Point where
  phase : Nat
  a : Nat
  b : Nat
  c : Nat
  d : Nat
deriving DecidableEq, BEq

def fieldInverse (x : Nat) : Nat := match x with
  | 1 => 1 | 2 => 4 | 3 => 5 | 4 => 2 | 5 => 3 | 6 => 6 | _ => 0

def chart (i : Nat) : Point :=
  let ph := i / 336
  let x := i % 336
  if x < 42 then
    let b := x/7+1
    ⟨ph,0,b,7-fieldInverse b,x%7⟩
  else
    let j := x-42
    let a := j/49+1
    let b := (j%49)/7
    let c := j%7
    ⟨ph,a,b,c,((1+b*c)*fieldInverse a)%7⟩

def index (x : Point) : Nat :=
  336*x.phase + if x.a = 0 then (x.b-1)*7+x.d else
    42 + (x.a-1)*49 + x.b*7 + x.c

def move (x : Point) (j : Fin 4) : Point :=
  if j = 0 then ⟨(x.phase+3)%6,x.b,(7-x.a)%7,x.d,(7-x.c)%7⟩
  else if j = 1 then ⟨(x.phase+3)%6,(7-x.b)%7,x.a,(7-x.d)%7,x.c⟩
  else if j = 2 then ⟨(x.phase+1)%6,x.a,(x.a+x.b)%7,x.c,(x.c+x.d)%7⟩
  else ⟨(x.phase+5)%6,x.a,(7+x.b-x.a)%7,x.c,(7+x.d-x.c)%7⟩

def inverseMove (a : Fin 4) : Fin 4 :=
  if a = 0 then 1 else if a = 1 then 0 else if a = 2 then 3 else 2

def next (x : Nat) (a : Fin 4) : Nat := index (move (chart x) a)

def packed : Nat := 0x394eb6c5eb49ce96c5ab4a4e97bda949cad6bd6b494e96b5ad48c676b5ef49da76a5eb6a5a769d6b5a5a77a52d5a5a55b52b4a5a91b56d6a5ad3ad2b4ad656a52b6ada93bce92b52d4ad6b5ad296a5a95ada5595a93b52b4ad2b3b56969d2d2acad5ad2d5b5295ad695a5a96956779d2d5a5694b4ab6b4eb4ad2b4b5ab68dad4a5696a4ad4ada95bced4ad693b4ed4b56f4b4ed3ad2b4aced5a5ad6b5212a56b7b4a53a52d7ad274a56d7b5273a5718b56729daf7b5a719e2f5946979da95a5695ada969d676a5ab5ad695a5a74a4655be2f628c643a4e62906441ce52904631ca528c64318c728824318e72904331d08314862208439487198e431086288e5318a6310c4310a330ce5394c5310e3294a6290e5394a630ca331487218862948729866294a6318a339083390c531487194c6214a530cc6390a5310a4390a619866314a729c85314a5314c438ca729c661948621886294c629c463108621ca3390a721904310a620ce4314c539cc620485398c620465294e61088529ce520c8531d0720c653250730c4439d0730c24294a5218a721886294a62188729885294a508cc741c87b56729ded7ad691ad6d5ad6729d6b5b5651a56b7b56729d6d7bda92952d9bced3a5a92bd2b5ad6d4b4eb3a4eb3b52d4ad6b4bcab6a4ed3bd276a52d3b4ed5a52f4b4eb5a56b5ad6769d2769d6b5a5695aced5bd295b4e93b52969da76ad297a5a75ad2b5ad6b3b4e93b4eb5ad2b4ad676ade94ada749da94b4ed79da74b5257a56b5ada969d6749d676a5a95ad697956d49da77a4ed4a5a76bdab394ef6bd6b48d2b6ad6b38ceb5adab18d2b5bda9394eb6bded494a96cced7bda70ad2b5a56b6a56b4b52d4ad696a5695ad2b59daf7b4e17398c4094a7318c410ca529cc3110a539cc4190a63a0e418ca64a0e618888394e330ca4310c4314a6314e231884310e519c85390c82188531067218a6290e3298c4294a6198c7214a621487214c330cc6294e5390a6294a629887194a53148729ca531865198a4390c4314a4394c3314a5318c519c8419c86298a6290c441087290e331c86210c511ca6314c6218862146619ca7298a621c653146321d2731483220e729482298e529462218c639421218c739082198e8384663a0e4310a5294a5310c4394e4310c5294a5290c53a0e618484b5ad6a4654ad6f69ca74a5af6a4e94adaf6a4e74ae316ace53bdef6b4e34a5ad5b46d6a52b4b5256a56d4ade76a56b49da76a5ab7a5a769d695a5676ad2d3a5a5595ab5a5ab6a52b5ad2b4b52d2acef3a5ab4ad296956d69d695a56b2b5295b56d49de7495a96a56b5ad694b52d4ad6d2acad49da95a56959dab3b4ed4bd6d4b4ed3ad6b4b4ef4a5ab4b4ab6a5694b5236adad4b5a75a56959ca75b62d5a4e74b62d5a5274bded4a4e55b5eb5a4a54b5ad6a4233b5af79d232adf17ad2b4b4e93b52d5ad6b5b52d3aced4ad2b4c5eb28d2f2218c839063214e839484214e839484215083948319ce831882210e739c8111ca6314c7198a629486218a731ca621886298a619ca5318a7118c5294a6298862984619c84394a5290c3318c3310a5314e421c65118a6218c6294a5314c4314c230ce421ca529486198c619885298a7210e3288c5310c6314a5298a2394c6298e3314c5290c4314e6394c4310c5314c3394a6314e2318a5294c5110c641c63190a7418a4210a741ca4210a841ca418cc7418c410c8739ce401ca2114e921884310c4314a621c86294c4390c4218863944229d2
def height (i : Nat) : Nat := (packed >>> (5*i))%32

/-- Each right edge has the claimed endpoint and inverse, its label rises by at
most one, and every positive label admits a predecessor. -/
def ValidAt (i : Nat) : Prop :=
  (height i = 0 ↔ i = 42) ∧
  index (chart i) = i ∧
  (∀ a : Fin 4, next i a < 2016 ∧ chart (next i a) = move (chart i) a ∧
      next (next i a) (inverseMove a) = i ∧ height (next i a) ≤ height i + 1) ∧
  (height i = 0 ∨ ∃ a : Fin 4, height (next i a) + 1 = height i)

instance (i : Nat) : Decidable (ValidAt i) := by unfold ValidAt; infer_instance
def chunk (k : Nat) : Bool :=
  (List.range 16).all (fun j => decide (ValidAt (16*k+j)))

private theorem block0 : chunk 0 = true := by decide +kernel
private theorem block1 : chunk 1 = true := by decide +kernel
private theorem block2 : chunk 2 = true := by decide +kernel
private theorem block3 : chunk 3 = true := by decide +kernel
private theorem block4 : chunk 4 = true := by decide +kernel
private theorem block5 : chunk 5 = true := by decide +kernel
private theorem block6 : chunk 6 = true := by decide +kernel
private theorem block7 : chunk 7 = true := by decide +kernel
private theorem block8 : chunk 8 = true := by decide +kernel
private theorem block9 : chunk 9 = true := by decide +kernel
private theorem block10 : chunk 10 = true := by decide +kernel
private theorem block11 : chunk 11 = true := by decide +kernel
private theorem block12 : chunk 12 = true := by decide +kernel
private theorem block13 : chunk 13 = true := by decide +kernel
private theorem block14 : chunk 14 = true := by decide +kernel
private theorem block15 : chunk 15 = true := by decide +kernel
private theorem block16 : chunk 16 = true := by decide +kernel
private theorem block17 : chunk 17 = true := by decide +kernel
private theorem block18 : chunk 18 = true := by decide +kernel
private theorem block19 : chunk 19 = true := by decide +kernel
private theorem block20 : chunk 20 = true := by decide +kernel
private theorem block21 : chunk 21 = true := by decide +kernel
private theorem block22 : chunk 22 = true := by decide +kernel
private theorem block23 : chunk 23 = true := by decide +kernel
private theorem block24 : chunk 24 = true := by decide +kernel
private theorem block25 : chunk 25 = true := by decide +kernel
private theorem block26 : chunk 26 = true := by decide +kernel
private theorem block27 : chunk 27 = true := by decide +kernel
private theorem block28 : chunk 28 = true := by decide +kernel
private theorem block29 : chunk 29 = true := by decide +kernel
private theorem block30 : chunk 30 = true := by decide +kernel
private theorem block31 : chunk 31 = true := by decide +kernel
private theorem block32 : chunk 32 = true := by decide +kernel
private theorem block33 : chunk 33 = true := by decide +kernel
private theorem block34 : chunk 34 = true := by decide +kernel
private theorem block35 : chunk 35 = true := by decide +kernel
private theorem block36 : chunk 36 = true := by decide +kernel
private theorem block37 : chunk 37 = true := by decide +kernel
private theorem block38 : chunk 38 = true := by decide +kernel
private theorem block39 : chunk 39 = true := by decide +kernel
private theorem block40 : chunk 40 = true := by decide +kernel
private theorem block41 : chunk 41 = true := by decide +kernel
private theorem block42 : chunk 42 = true := by decide +kernel
private theorem block43 : chunk 43 = true := by decide +kernel
private theorem block44 : chunk 44 = true := by decide +kernel
private theorem block45 : chunk 45 = true := by decide +kernel
private theorem block46 : chunk 46 = true := by decide +kernel
private theorem block47 : chunk 47 = true := by decide +kernel
private theorem block48 : chunk 48 = true := by decide +kernel
private theorem block49 : chunk 49 = true := by decide +kernel
private theorem block50 : chunk 50 = true := by decide +kernel
private theorem block51 : chunk 51 = true := by decide +kernel
private theorem block52 : chunk 52 = true := by decide +kernel
private theorem block53 : chunk 53 = true := by decide +kernel
private theorem block54 : chunk 54 = true := by decide +kernel
private theorem block55 : chunk 55 = true := by decide +kernel
private theorem block56 : chunk 56 = true := by decide +kernel
private theorem block57 : chunk 57 = true := by decide +kernel
private theorem block58 : chunk 58 = true := by decide +kernel
private theorem block59 : chunk 59 = true := by decide +kernel
private theorem block60 : chunk 60 = true := by decide +kernel
private theorem block61 : chunk 61 = true := by decide +kernel
private theorem block62 : chunk 62 = true := by decide +kernel
private theorem block63 : chunk 63 = true := by decide +kernel
private theorem block64 : chunk 64 = true := by decide +kernel
private theorem block65 : chunk 65 = true := by decide +kernel
private theorem block66 : chunk 66 = true := by decide +kernel
private theorem block67 : chunk 67 = true := by decide +kernel
private theorem block68 : chunk 68 = true := by decide +kernel
private theorem block69 : chunk 69 = true := by decide +kernel
private theorem block70 : chunk 70 = true := by decide +kernel
private theorem block71 : chunk 71 = true := by decide +kernel
private theorem block72 : chunk 72 = true := by decide +kernel
private theorem block73 : chunk 73 = true := by decide +kernel
private theorem block74 : chunk 74 = true := by decide +kernel
private theorem block75 : chunk 75 = true := by decide +kernel
private theorem block76 : chunk 76 = true := by decide +kernel
private theorem block77 : chunk 77 = true := by decide +kernel
private theorem block78 : chunk 78 = true := by decide +kernel
private theorem block79 : chunk 79 = true := by decide +kernel
private theorem block80 : chunk 80 = true := by decide +kernel
private theorem block81 : chunk 81 = true := by decide +kernel
private theorem block82 : chunk 82 = true := by decide +kernel
private theorem block83 : chunk 83 = true := by decide +kernel
private theorem block84 : chunk 84 = true := by decide +kernel
private theorem block85 : chunk 85 = true := by decide +kernel
private theorem block86 : chunk 86 = true := by decide +kernel
private theorem block87 : chunk 87 = true := by decide +kernel
private theorem block88 : chunk 88 = true := by decide +kernel
private theorem block89 : chunk 89 = true := by decide +kernel
private theorem block90 : chunk 90 = true := by decide +kernel
private theorem block91 : chunk 91 = true := by decide +kernel
private theorem block92 : chunk 92 = true := by decide +kernel
private theorem block93 : chunk 93 = true := by decide +kernel
private theorem block94 : chunk 94 = true := by decide +kernel
private theorem block95 : chunk 95 = true := by decide +kernel
private theorem block96 : chunk 96 = true := by decide +kernel
private theorem block97 : chunk 97 = true := by decide +kernel
private theorem block98 : chunk 98 = true := by decide +kernel
private theorem block99 : chunk 99 = true := by decide +kernel
private theorem block100 : chunk 100 = true := by decide +kernel
private theorem block101 : chunk 101 = true := by decide +kernel
private theorem block102 : chunk 102 = true := by decide +kernel
private theorem block103 : chunk 103 = true := by decide +kernel
private theorem block104 : chunk 104 = true := by decide +kernel
private theorem block105 : chunk 105 = true := by decide +kernel
private theorem block106 : chunk 106 = true := by decide +kernel
private theorem block107 : chunk 107 = true := by decide +kernel
private theorem block108 : chunk 108 = true := by decide +kernel
private theorem block109 : chunk 109 = true := by decide +kernel
private theorem block110 : chunk 110 = true := by decide +kernel
private theorem block111 : chunk 111 = true := by decide +kernel
private theorem block112 : chunk 112 = true := by decide +kernel
private theorem block113 : chunk 113 = true := by decide +kernel
private theorem block114 : chunk 114 = true := by decide +kernel
private theorem block115 : chunk 115 = true := by decide +kernel
private theorem block116 : chunk 116 = true := by decide +kernel
private theorem block117 : chunk 117 = true := by decide +kernel
private theorem block118 : chunk 118 = true := by decide +kernel
private theorem block119 : chunk 119 = true := by decide +kernel
private theorem block120 : chunk 120 = true := by decide +kernel
private theorem block121 : chunk 121 = true := by decide +kernel
private theorem block122 : chunk 122 = true := by decide +kernel
private theorem block123 : chunk 123 = true := by decide +kernel
private theorem block124 : chunk 124 = true := by decide +kernel
private theorem block125 : chunk 125 = true := by decide +kernel

private theorem blocks_pass : (List.range 126).all chunk = true := by
  change (chunk 0 && (chunk 1 && (chunk 2 && (chunk 3 && (chunk 4 && (chunk 5 && (chunk 6 && (chunk 7 && (chunk 8 && (chunk 9 && (chunk 10 && (chunk 11 && (chunk 12 && (chunk 13 && (chunk 14 && (chunk 15 && (chunk 16 && (chunk 17 && (chunk 18 && (chunk 19 && (chunk 20 && (chunk 21 && (chunk 22 && (chunk 23 && (chunk 24 && (chunk 25 && (chunk 26 && (chunk 27 && (chunk 28 && (chunk 29 && (chunk 30 && (chunk 31 && (chunk 32 && (chunk 33 && (chunk 34 && (chunk 35 && (chunk 36 && (chunk 37 && (chunk 38 && (chunk 39 && (chunk 40 && (chunk 41 && (chunk 42 && (chunk 43 && (chunk 44 && (chunk 45 && (chunk 46 && (chunk 47 && (chunk 48 && (chunk 49 && (chunk 50 && (chunk 51 && (chunk 52 && (chunk 53 && (chunk 54 && (chunk 55 && (chunk 56 && (chunk 57 && (chunk 58 && (chunk 59 && (chunk 60 && (chunk 61 && (chunk 62 && (chunk 63 && (chunk 64 && (chunk 65 && (chunk 66 && (chunk 67 && (chunk 68 && (chunk 69 && (chunk 70 && (chunk 71 && (chunk 72 && (chunk 73 && (chunk 74 && (chunk 75 && (chunk 76 && (chunk 77 && (chunk 78 && (chunk 79 && (chunk 80 && (chunk 81 && (chunk 82 && (chunk 83 && (chunk 84 && (chunk 85 && (chunk 86 && (chunk 87 && (chunk 88 && (chunk 89 && (chunk 90 && (chunk 91 && (chunk 92 && (chunk 93 && (chunk 94 && (chunk 95 && (chunk 96 && (chunk 97 && (chunk 98 && (chunk 99 && (chunk 100 && (chunk 101 && (chunk 102 && (chunk 103 && (chunk 104 && (chunk 105 && (chunk 106 && (chunk 107 && (chunk 108 && (chunk 109 && (chunk 110 && (chunk 111 && (chunk 112 && (chunk 113 && (chunk 114 && (chunk 115 && (chunk 116 && (chunk 117 && (chunk 118 && (chunk 119 && (chunk 120 && (chunk 121 && (chunk 122 && (chunk 123 && (chunk 124 && (chunk 125 && true)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = true
  simp only [block0, block1, block2, block3, block4, block5, block6, block7, block8, block9, block10, block11, block12, block13, block14, block15, block16, block17, block18, block19, block20, block21, block22, block23, block24, block25, block26, block27, block28, block29, block30, block31, block32, block33, block34, block35, block36, block37, block38, block39, block40, block41, block42, block43, block44, block45, block46, block47, block48, block49, block50, block51, block52, block53, block54, block55, block56, block57, block58, block59, block60, block61, block62, block63, block64, block65, block66, block67, block68, block69, block70, block71, block72, block73, block74, block75, block76, block77, block78, block79, block80, block81, block82, block83, block84, block85, block86, block87, block88, block89, block90, block91, block92, block93, block94, block95, block96, block97, block98, block99, block100, block101, block102, block103, block104, block105, block106, block107, block108, block109, block110, block111, block112, block113, block114, block115, block116, block117, block118, block119, block120, block121, block122, block123, block124, block125, Bool.true_and]

theorem valid_at (i : Nat) (hi : i < 2016) : ValidAt i := by
  have hk : i/16 < 126 := by omega
  have hj : i%16 < 16 := Nat.mod_lt _ (by decide)
  have hc := List.all_eq_true.mp blocks_pass (i/16) (List.mem_range.mpr hk)
  unfold chunk at hc
  have hv := List.all_eq_true.mp hc (i%16) (List.mem_range.mpr hj)
  have he : 16*(i/16)+i%16 = i := by omega
  rw [he] at hv
  exact of_decide_eq_true hv

/-- Exact signed word spelling in the chart of the physical group. -/
inductive ReachesIn : Nat → Nat → Prop where
  | root : ReachesIn 42 0
  | step {x d} (h : ReachesIn x d) (j : Fin 4) : ReachesIn (next x j) (d+1)

theorem reachable_bound {x d : Nat} (h : ReachesIn x d) : x < 2016 ∧ height x ≤ d := by
  induction h with
  | root => decide
  | @step x d h j ih =>
    have edge := (valid_at x ih.1).2.2.1 j
    exact ⟨edge.1, by have bound := edge.2.2.2; omega⟩

theorem distance_attained (h : Nat) :
    ∀ x, x < 2016 → height x = h → ReachesIn x h := by
  induction h with
  | zero =>
    intro x hx hzero
    have hroot := (valid_at x hx).1.mp hzero
    subst x
    exact .root
  | succ d ih =>
    intro x hx hs
    obtain zero | ⟨a, ha⟩ := (valid_at x hx).2.2.2
    · omega
    · have e := (valid_at x hx).2.2.1 a
      have hg : height (next x a) = d := by omega
      have path := ReachesIn.step (ih (next x a) e.1 hg) (inverseMove a)
      rw [e.2.2.1] at path
      exact path

theorem exact_distances (x : Nat) (hx : x < 2016) :
    ReachesIn x (height x) ∧ ∀ d, ReachesIn x d → height x ≤ d :=
  ⟨distance_attained _ x hx rfl, fun _ h => (reachable_bound h).2⟩

def sphere (d : Nat) := (List.range 2016).countP (fun i => height i == d)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem exact_spheres : sphere 10 = 256 ∧ sphere 11 = 246 ∧ sphere 12 = 250 := by
  decide +kernel

theorem no_unimodal_peak : ¬∃ m : Nat,
    (∀ i < m, sphere i ≤ sphere (i+1)) ∧ (∀ i, m ≤ i → sphere (i+1) ≤ sphere i) := by
  rintro ⟨m, hg, hd⟩
  obtain ⟨h10,h11,h12⟩ := exact_spheres
  by_cases hm : 10 < m
  · have hh := hg 10 hm
    change sphere 10 ≤ sphere 11 at hh
    omega
  · have hh := hd 11 (by omega)
    change sphere 12 ≤ sphere 11 at hh
    omega

end CayleyGrowth.CanonicalFortyTwo

#print axioms CayleyGrowth.CanonicalFortyTwo.valid_at
#print axioms CayleyGrowth.CanonicalFortyTwo.exact_distances
#print axioms CayleyGrowth.CanonicalFortyTwo.exact_spheres
#print axioms CayleyGrowth.CanonicalFortyTwo.no_unimodal_peak
