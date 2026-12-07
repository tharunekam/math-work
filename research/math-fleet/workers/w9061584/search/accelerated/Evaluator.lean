import W9061584.SearchData

namespace W9061584.Search

def limit : ℕ := 10^21
def primeAt (i : ℕ) : ℕ :=
  if i < primes.size then (primeLookupWord (i/16) >>> (13*(i%16))) % 8192 else 0

/-- Numerator and denominator of the upper abundancy bound for the next r primes. -/
def floorPair (i : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | r+1 =>
    let z := floorPair i r
    let p := primeAt (i+r)
    (z.1*p, z.2*(p-1))

def viable (a s i m : ℕ) : Bool :=
  let h := floorPair i m
  decide (a*h.1 < limit ∧ 2*a*h.2 < s*h.1)

def covered (a δ : ℕ) : Bool :=
  (cores δ).any fun k => a % k == 0

/-- Strip all powers of p and accumulate sigma(p^e). none refuses insufficient fuel. -/
def peel (p : ℕ) : ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _, _ => none
  | f+1, r, s => if r%p=0 then peel p f (r/p) (s*p+1) else some (r,s)

def strideProduct (j : ℕ) : ℕ :=
  (0xe78c749d7a11969510d65ae765d179166ace77a49258cc2c92aa997283d1113556490c3a9879e9b1e5cf39e2c289558a598c46c45d87137607073a9108c8aef2bac76879ce5880ea7cdd09822f8a26d41e60066f9e6b060a6e0c108efdfe9984113f6cfd77679c27cc223df10dfe436504285ba2b3fc867034ec9e3af6d6a2613e581d143aff0eba370d0311d823caaa5a7b6c07926399d2f7745847c45e3d9dc90a17ef0225b8e6ad6dbbcc9abdea617dfc264c61ab26887ef39723ace7016204284642a40673b9acdb019e72d393303b76341f91a684ff00fe0dc2adcf5623417a9d6ca73e030b0e79774ae26d6dbede1900ae701e6f867717ff669246cd1143cec419166bf50cdcfd804100746bace365a744126b376e4dc586b7be0a44ad040a9a1cf44700520da849ba0a8fe314de6afc4493be058d95814c3c302371530033cb4dfbcf8faa1587e012795256b4d273cff173eb517cdf9900205889e38b5b7c076401a5ab4f3b32e2e39904b8f3f468a3f10015e72256c343e880b5422c9f3a50fb0ba8ec35859de9f44fd3000df8cfbb41826bbdfa91daf4f98e234be9058e8205c52778a700088b832c1548af95084109b822b402a23e199873554aecfeff00055768b52a6d344502aabb63fd22315a0f1648e58ce00c632f0003425f2273eef0b6163cd7f4f106fed9eae9787a6f9cb2a0670001e775b1786d67c4e6b80048cd2f63020d4606bc575c02cacb000127ad906f3064ae8ad670411f2bd160d38ab9ad5d9dd610c50000ad0330d4c636f2e5f2b254556f679ae8158f6d439e6bb4ab0000671c42f4679721726640beb4a9bf7892e78485c9947bb10f00003a0217e7bbf8f1a74afc3628433709b0d19ba93f3593ff79000021453b528d0b4d465abc88cfa7991d1ea290f0db058fe5b100001400658c62ea1e7de18eb0365c20b59d83ea5b1bbfca052300000a7d125e09250eb58e3058a82c9d00aba6c25a5ca0a65069000005bfd99ba5a21d06d51206f25614a258ed0726d625df6817000002be712cd86756a970422135d54fbd5e6b303e1d73181db500000149790f97c13d28e32ecaace78aed63284bfb2bc5f3c9b30000009bc9145073a76c59b658377d1098419b2b73140f775afd000000525e5fe378449c6d2340024ed2549de09201722b4f61b100000029108de643c8f88839bd89cec2009a4a0e72922419c91f0000000f8817a638ef5fa703bae06d497752ab16fcb257025b0d00000007646046af9a689e738b183dabed8efdda99127374ff550000000307a6d42fb58fb7c268f2597f503ee46d6fd0a4276fb7000000012c1bcde935b44503b6bac5ee562d6022bdce6383119d000000007373a2aebc3d8f8a49459a17b83007350c4df6532dc900000000265d2889c353c2ea867cc34002855d849f568ed9485f000000000b88f53cac99cd9c1b47d6de0ac73cbd74b3638412b10000000003d4c5c7929fe1bc74c6b974c4392344a87fb3c33261000000000135c91b11dad8d198a4459034a89799f3186bfb670900000000004adc9d61b8759cd772d11059cf0d127e2f5bf610cd000000000011eadbd28c0aa64b30024b6d82889261887b60ee130000000000034bdb81c9a618e97c634cf3298c92e15d0dbd13cd000000000000addbdad4850eaac2ca264bf99ded3e1f07919ac900000000000018d9c0f87c89b6c258071aa0760b134a7883db050000000000000307f14315d45758412383e07ae6cf15b045d01d000000000000003efcd084e667c855f19eb5c6c8ea119a7b218900000000000000050b7f3ca2087c69c20ac11fbf32ef6e4e115300000000000000002b36d26a9127100a6890fc77c9925f85d953000000000000000000fb3a2e2b7a912ba638bcd1ad63e3cf6ad1000000000000000000018fff02e26261079121f13b5d127efec900000000000000000000008667de4dc3a6791d5260ea82afd88300000000000000000000000000cbadfa429cce372785e4e53da7000000000000000000000000000000000001c443f2f861d29c3a >>> (208*j)) % (2^208)

/-- All retained tables are separately certified by StrideSound.field_divides. -/
def primeStride (r i : ℕ) : ℕ :=
  if i%16=0 ∧ i+16 ≤ primes.size ∧ Nat.gcd r (strideProduct (i/16))=1 then 16 else 1

/-- zero denotes a certified exhaustion of possible small factors, none a table overflow. -/
def smallFactor (r m : ℕ) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | f+1, i =>
    let p := primeAt i
    if p < 2 then none else
    if r < p^(max 3 m) then some 0 else
    if r%p=0 then some p else smallFactor r m f (i+primeStride r i)

def squarefreePairPossible (r z lo : ℕ) : Bool :=
  let b := z-r-1
  if b*b < 4*r then false else
  let D := b*b-4*r
  let q := Nat.sqrt D
  decide (q*q=D ∧ (b-q)%2=0 ∧ lo  ≤  (b-q)/2)

/-- The last cofactor is rejected solely by necessary conditions. -/
def tailReject : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | m+1, r, z, lo =>
    if r < lo^(m+1) ∨ z  ≤  r ∨ r%2=0 then true else
    if m=0 then
      let d := z-r
      let p := (z-1)/d
      if (z-1)%d ≠ 0 ∨ p<lo ∨ r<p ∨ p<2 then true else
      match peel p 74 r 1 with
      | some (rest,_) => rest != 1
      | none => false
    else if m=1 && squarefreePairPossible r z lo then false else
      match smallFactor r (m+1) (primes.size+1) 0 with
      | none => false
      | some 0 => true
      | some p =>
        if p<lo then true else
        match peel p 74 r 1 with
        | none => false
        | some (rest,gs) =>
          if z%gs ≠ 0 then true else tailReject m rest (z/gs) (p+1)

def residueScan (a s δ m lo top step : ℕ) : ℕ → ℕ → Bool
  | 0, r => decide (top < r)
  | fuel+1, r =>
    if top<r then true else
    tailReject m r ((2*a*r+δ)/s) lo &&
      residueScan a s δ m lo top step fuel (r+step)

def crtCheck (a s g m lo top modl : ℕ) (ds : List ℕ) : Bool :=
  let inv := Nat.gcdA (2*a/g) modl
  ds.all fun δ =>
    let r : ℕ := ((-((δ/g : ℕ) : ℤ)*inv) % (modl : ℤ)).toNat
    residueScan a s δ m lo top modl 18 (if r=0 then modl else r)

/-- The continuation accepts larger prefixes with one fewer prime left. -/
def powerScan (cont : ℕ → ℕ → Bool) (p next a s idx left : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f+1, pp, gs =>
    let aa := a*pp
    let ss := s*gs
    if limit ≤ aa ∨ 2*aa ≤ ss ∨ limit ≤ aa*next^left then true else
    (!viable aa ss idx left || cont aa ss) &&
      powerScan cont p next a s idx left f (pp*p) (gs*p+1)

def primeScan (cont : ℕ → ℕ → ℕ → Bool) (a s left : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, i =>
    if primes.size < i+left+1 then false else
    if !viable a s i (left+1) then true else
    let p := primeAt i
    let q := primeAt (i+1)
    powerScan (fun aa ss => cont aa ss (i+1)) p q a s (i+1) left 74 p (p+1) &&
      primeScan cont a s left f (i+1)

/-- A returns the product of earlier prime powers, S their multiplicative divisor sum.
The remaining primes are strictly increasing, with the first at least primeAt i. -/
def verify : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _ => false
  | m+1, a, s, i, ds =>
    if limit ≤ a ∨ 2*a ≤ s then true else
    let g := Nat.gcd s (2*a)
    let ds := ds.filter fun δ => δ%g==0 && !covered a δ
    if ds.isEmpty then true else
    let top := (limit-1)/a
    let modl := s/g
    if m>0 && top/modl ≤ 16 then crtCheck a s g (m+1) (primeAt i) top modl ds
    else if m=0 then false
    else primeScan (fun aa ss j => verify m aa ss j ds) a s m primes.size i

def checkExponent (e : ℕ) : Bool :=
  let a := 3^e
  verify 9 a ((3*a-1)/2) 3 goals

end W9061584.Search
