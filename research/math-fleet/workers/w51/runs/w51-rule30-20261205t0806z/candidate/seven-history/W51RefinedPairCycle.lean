import W51BlackPairDelay

/-! A 20-edge cycle in the adaptive prefix partition. The encoded
windows realize the individual directed edges under the canonical
black-wall reset. Their 169 ticks give a sharp average of 169/20
for potentials which depend on this partition. -/
namespace W51.RefinedPairCycle
open W51.SevenHistory W51.BlackPairDelay

private def splits (k p : Nat) : Bool :=
  match k with
  | 20 => ([44,3116,3667,28243,62259,69203,95027,115635,124332,148275,150572,166956,192083,200275,208812,232492,279347,281644,326131,357171,412716,443187,443315,448556,455475,462419,494636,522284,527404,527955,537004,559995,561971,586547,639923,648620,650835,672563,674860,705459,724563,752044,756780,770867,783155,789548,803635,822316,850419,855635,881459,889651,902067,937004,953388,967603,978515,979763,986707,1012531,1018924,1019475,1046572] : List Nat).contains p
  | 21 => ([44,3116,69203,150572,200275,279347,281644,412716,462419,522284,527404,527955,650835,672563,756780,822316,937004,978515,979763,986707,1048620,1076819,1199148,1240659,1510995,1543212,1575980,1585580,1721139,1723436,1773139,1800620,1838124,1852211,1870892,1904211,1985580,2001964,2028339,2035283,2067500,2068051,2095148] : List Nat).contains p
  | 22 => ([462419,527955,756780,1199148,1773139,1852211,1870892,1985580,2035283,2067500,2068051,2166355,2376499,2853932,2919468,3034156,3076915,3083859,3145772,3296300,3608147,3870291,4001363,4099116,4132435,4192300] : List Nat).contains p
  | 23 => ([462419,527955,756780,1199148,1773139,1852211,1870892,1985580,2035283,2067500,2068051,2166355,2853932,2919468,3034156,3083859,3145772,3296300,3870291,4001363,4099116,4192300,4722259,4951084,5967443,6179884,6229587,6261804,6570803,7113772,7228460,7271219,7802451,8064595] : List Nat).contains p
  | 24 => ([462419,756780,1199148,1773139,2067500,2853932,3083859,3296300,4001363,4192300,5967443,6179884,6261804,7271219,7802451,9587756,10423891,13110867,14568492,15659827,16191059,16453203] : List Nat).contains p
  | 25 => ([756780,1773139,2853932,3296300,4192300,5967443,6179884,6261804,14568492,16191059,17533996,17976364,18844716,19861075,22744659,24048435,24579667,27201107,29888083,31345708] : List Nat).contains p
  | 26 => ([4192300,6179884,17976364,19861075,27201107,29888083,35327571,36408364,39734316,39816236,48122924,53415507,57602867,60755539,63442515] : List Nat).contains p
  | 27 => ([4192300,17976364,35327571,57602867,60755539,96996947,103517228,115231788,124711731,127864403,130551379] : List Nat).contains p
  | 28 => ([17976364,35327571,138410028,191820595,264769107] : List Nat).contains p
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
        b+value (key word)) : 169*a≤20*b := by
  have edge0 := law 489623123 (by decide)
  have edge1 := law 509578284 (by decide)
  have edge2 := law 8595902035 (by decide)
  have edge3 := law 2284997676 (by decide)
  have edge4 := law 18515693139 (by decide)
  have edge5 := law 1982565420 (by decide)
  have edge6 := law 2308902483 (by decide)
  have edge7 := law 120294444 (by decide)
  have edge8 := law 11472467 (by decide)
  have edge9 := law 429100 (by decide)
  have edge10 := law 30641747 (by decide)
  have edge11 := law 977964 (by decide)
  have edge12 := law 2529779 (by decide)
  have edge13 := law 33670067 (by decide)
  have edge14 := law 17337211 (by decide)
  have edge15 := law 4559440940 (by decide)
  have edge16 := law 303763027 (by decide)
  have edge17 := law 8607910956 (by decide)
  have edge18 := law 2143817299 (by decide)
  have edge19 := law 4603137068 (by decide)
  change a*9+value 241142828≤b+value 221187667 at edge0
  change a*8+value 73076307≤b+value 241142828 at edge1
  change a*9+value 70405164≤b+value 73076307 at edge2
  change a*8+value 530517587≤b+value 70405164 at edge3
  change a*9+value 371952684≤b+value 530517587 at edge4
  change a*8+value 161418835≤b+value 371952684 at edge5
  change a*9+value 53185580≤b+value 161418835 at edge6
  change a*8+value 28249683≤b+value 53185580 at edge7
  change a*9+value 1477676≤b+value 28249683 at edge8
  change a*8+value 1281619≤b+value 1477676 at edge9
  change a*9+value 2026540≤b+value 1281619 at edge10
  change a*8+value 1481203≤b+value 2026540 at edge11
  change a*9+value 2212787≤b+value 1481203 at edge12
  change a*9+value 2657147≤b+value 2212787 at edge13
  change a*7+value 2329644≤b+value 2657147 at edge14
  change a*8+value 840633939≤b+value 2329644 at edge15
  change a*9+value 554847276≤b+value 840633939 at edge16
  change a*8+value 1070075475≤b+value 554847276 at edge17
  change a*9+value 173952044≤b+value 1070075475 at edge18
  change a*8+value 221187667≤b+value 173952044 at edge19
  omega

#print axioms key
#print axioms necessary_ratio
end W51.RefinedPairCycle
