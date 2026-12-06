import W51BlackPairDelay

/-! A 22-edge cycle in the adaptive prefix partition. The encoded
windows realize the individual directed edges under the canonical
black-wall reset. Their 186 ticks give a sharp average of 93/11
for potentials which depend on this partition. -/
namespace W51.AdaptivePairCycle
open W51.SevenHistory W51.BlackPairDelay

private def splits (k p : Nat) : Bool :=
  match k with
  | 20 => ([44,3116,3667,28243,62259,69203,95027,148275,150572,166956,192083,200275,279347,281644,357171,412716,443187,448556,455475,462419,494636,522284,527404,527955,537004,586547,650835,672563,674860,724563,752044,756780,770867,783155,789548,803635,822316,855635,881459,937004,953388,978515,979763,986707,1012531,1018924,1019475,1046572] : List Nat).contains p
  | 21 => ([3116,69203,150572,200275,279347,281644,412716,462419,522284,527404,527955,650835,672563,756780,822316,937004,978515,979763,986707,1048620,1076819,1199148,1240659,1510995,1575980,1585580,1721139,1723436,1773139,1800620,1838124,1852211,1870892,1904211,1985580,2001964,2028339,2035283,2067500,2068051,2095148] : List Nat).contains p
  | 22 => ([462419,527955,756780,1199148,1773139,1852211,1870892,1985580,2035283,2067500,2068051,2166355,2376499,2853932,2919468,3034156,3076915,3083859,3145772,3296300,3608147,3870291,4001363,4099116,4132435,4192300] : List Nat).contains p
  | 23 => ([462419,527955,756780,1199148,1773139,1852211,1870892,1985580,2035283,2067500,2068051,2166355,2853932,2919468,3034156,3083859,3145772,3296300,3870291,4001363,4099116,4192300,4722259,4951084,5967443,6179884,6229587,6261804,6570803,7113772,7228460,7271219,7802451,8064595] : List Nat).contains p
  | 24 => ([462419,756780,1199148,1773139,2067500,2853932,3083859,3296300,4192300,5967443,6179884,6261804,7271219,7802451,9587756,10423891,13110867,14568492,15659827,16191059,16453203] : List Nat).contains p
  | 25 => ([756780,1773139,2853932,4192300,6179884,6261804,14568492,17976364,19861075,24048435,27201107,29888083,31345708] : List Nat).contains p
  | 26 => ([4192300,17976364,29888083,35327571,36408364,48122924,57602867,60755539,63442515] : List Nat).contains p
  | 27 => ([4192300,17976364,35327571,57602867,96996947,115231788,124711731,130551379] : List Nat).contains p
  | 28 => ([138410028,191820595] : List Nat).contains p
  | _ => false

private def descend (x : Nat) : Nat → Nat → Nat
  | 0,k => 2^k+x%2^k
  | f+1,k =>
    let p := x%2^k
    if splits k p then descend x f (k+1) else 2^k+p

/-- Width and contents of the first unsplit eastern prefix. -/
def key (x : Nat) : Nat := descend x 9 20

theorem necessary_ratio (value : Nat → Int) (a b : Int)
    (law : ∀ word : Nat, word<2^40 →
      a*(delay word : Int)+value (key (east 511 word (delay word) >>> 2))≤
        b+value (key word)) : 93*a≤11*b := by
  have edge0 := law 288296531 (by decide)
  have edge1 := law 119508012 (by decide)
  have edge2 := law 4311158355 (by decide)
  have edge3 := law 34497252396 (by decide)
  have edge4 := law 2543783507 (by decide)
  have edge5 := law 506170412 (by decide)
  have edge6 := law 631180883 (by decide)
  have edge7 := law 487296044 (by decide)
  have edge8 := law 138219091 (by decide)
  have edge9 := law 2097196 (by decide)
  have edge10 := law 561971 (by decide)
  have edge11 := law 15937452 (by decide)
  have edge12 := law 889651 (by decide)
  have edge13 := law 648620 (by decide)
  have edge14 := law 326131 (by decide)
  have edge15 := law 64865203 (by decide)
  have edge16 := law 15240059 (by decide)
  have edge17 := law 4559440940 (by decide)
  have edge18 := law 303763027 (by decide)
  have edge19 := law 7534169132 (by decide)
  have edge20 := law 2143817299 (by decide)
  have edge21 := law 4603137068 (by decide)
  change a*9+value 52399148≤b+value 86969939 at edge0
  change a*8+value 49745491≤b+value 52399148 at edge1
  change a*9+value 36850732≤b+value 49745491 at edge2
  change a*8+value 262082131≤b+value 36850732 at edge3
  change a*9+value 237734956≤b+value 262082131 at edge4
  change a*8+value 94309971≤b+value 237734956 at edge5
  change a*9+value 51088428≤b+value 94309971 at edge6
  change a*8+value 20778579≤b+value 51088428 at edge7
  change a*9+value 2097196≤b+value 20778579 at edge8
  change a*8+value 1610547≤b+value 2097196 at edge9
  change a*9+value 1257388≤b+value 1610547 at edge10
  change a*8+value 1938227≤b+value 1257388 at edge11
  change a*9+value 1697196≤b+value 1938227 at edge12
  change a*8+value 1374707≤b+value 1697196 at edge13
  change a*9+value 1950643≤b+value 1374707 at edge14
  change a*9+value 1608571≤b+value 1950643 at edge15
  change a*7+value 1281068≤b+value 1608571 at edge16
  change a*8+value 303763027≤b+value 1281068 at edge17
  change a*9+value 286411820≤b+value 303763027 at edge18
  change a*8+value 533204563≤b+value 286411820 at edge19
  change a*9+value 106843180≤b+value 533204563 at edge20
  change a*8+value 86969939≤b+value 106843180 at edge21
  omega

#print axioms key
#print axioms necessary_ratio
end W51.AdaptivePairCycle
