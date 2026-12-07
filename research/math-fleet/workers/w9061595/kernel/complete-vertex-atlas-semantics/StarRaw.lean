import Init
namespace E19Star.Raw

def triplesWord : Nat := 0xa98a97a87987a96a86986a76976876a95a85985a75975875a65965865765a94a84984a74974874a64964864764a54954854754654a93a83983a73973873a63963863763a53953853753653a43943843743643543a92a82982a72972872a62962862762a52952852752652a42942842742642542a32932832732632532432a91a81981a71971871a61961861761a51951851751651a41941841741641541a31931831731631531431a21921821721621521421321a90a80980a70970870a60960860760a50950850750650a40940840740640540a30930830730630530430a20920820720620520420320a10910810710610510410310210
def armsWord : Nat := 0xa498a397a287a0969f869d769a9599859775946590948f848d748a648654819380837e737b63775372436c926b826972666262525d42573250914f814d714a61465141413b3134212c902b802970266022501d40173010200810

def xyz (i : Nat) : Nat × Nat × Nat :=
  let v := triplesWord >>> (12*i)
  (v &&& 15, (v >>> 4) &&& 15, (v >>> 8) &&& 15)

def arm (i : Nat) : Nat × Nat × Nat :=
  let v := armsWord >>> (16*i)
  (v &&& 15, (v >>> 4) &&& 15, (v >>> 8) &&& 255)

def ell (labels : List Nat) (v : Nat) : Nat := (labels[v]?.getD 0) % 11
def bit (v color : Nat) : Nat := 1 <<< (11*color+v)

def use (i color : Nat) : Nat :=
  let (a,b,c) := xyz i
  bit a color ||| (bit b color ||| bit c color)

def edges (labels : List Nat) (i : Nat) : Nat :=
  let (a,b,c) := xyz i
  let x := ell labels a
  let y := ell labels b
  let z := ell labels c
  let ab := (x+y)%11
  let ac := (x+z)%11
  let bc := (y+z)%11
  bit a ab ||| (bit b ab ||| (bit a ac ||| (bit c ac ||| (bit b bc ||| bit c bc))))

def self (labels : List Nat) : Nat :=
  (List.range 11).foldr (fun v m => bit v ((ell labels v + ell labels v)%11) ||| m) 0

def labelOK (labels : List Nat) : Bool :=
  (List.range 11).all fun v => labels.idxOf (ell labels v) % 11 == v

structure BaseSummary where
  used : Nat
  links : Nat
  good : Bool

def summarize (labels : List Nat) : List Nat → List Nat → BaseSummary
  | [], _ => ⟨0,0,true⟩
  | i::is, cs =>
    let base := summarize labels is cs.tail
    let u := use i ((cs.headD 0)%11)
    ⟨u ||| base.used,edges labels i ||| base.links,
      decide (i<165) && base.good && (u &&& base.used == 0)⟩

def rawArmOK (labels : List Nat) (left right i seen available : Nat) : Bool :=
  let (a,b,t) := arm i
  let partner := if left.testBit i then a else if right.testBit i then b else 10
  let c := (ell labels 10 + ell labels partner) % 11
  let u := use t c
  (u &&& seen == 0) && (u &&& (available ||| edges labels t) == u)

def chartBody (B labels colors : List Nat) (left right spare : Nat) : Bool :=
  let base := summarize labels B colors
  let allowed := self labels ||| base.links
  base.good && (base.used &&& allowed == base.used) &&
    (List.range 45).all (fun i => if ((left ||| right) ||| spare).testBit i then
      rawArmOK labels left right i base.used allowed else true)

def chartCore (B labels colors : List Nat) (left right spare : Nat) : Bool :=
  labelOK labels && chartBody B labels colors left right spare

end E19Star.Raw
