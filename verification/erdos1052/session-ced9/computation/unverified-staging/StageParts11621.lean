import PureNumericDefault
open WitegForest WitegNumericInstructions
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
namespace StageParts11621
def cfg : Config := {(makeConfig 11621 53 .ordinary) with base:=⟨168958882208313335897386178767837454250459784322211976822304310602095799624761939134769776590183616059429195441688249958126362769751774516920438079149656511383515633466048390246467647898652372023162305,168958882208313335897386178767835371670951321600127350441444640982980938353216324739872278374484176109429907834070369628828152975752469812841842569574853079199829324125589032124116324114520359590428672⟩,tailCap:=⟨1757490507171090763342040896707500613100695484503050846339521964933120,1757490507171090373067170557781933744055932424211046624306016780592841⟩,valid:=true}
def packet : WitegRawTerminals.Packet := ⟨[8192, 131072, 524288, 2147483648],⟨92075091245228463334746921001353795541095857343282785212252590621780221330851058679808,92075091244207109765327362021358028164929867218577740161523527408802495518677853741568⟩⟩
theorem cfg_eq : makeConfig 11621 53 .ordinary = cfg := by
  have data : ((makeConfig 11621 53 .ordinary).base.num, (makeConfig 11621 53 .ordinary).base.den,
    (makeConfig 11621 53 .ordinary).tailCap.num, (makeConfig 11621 53 .ordinary).tailCap.den,
    (makeConfig 11621 53 .ordinary).valid) =
    (cfg.base.num,cfg.base.den,cfg.tailCap.num,cfg.tailCap.den,cfg.valid) := by decide +kernel
  have generic (c : Config) (b t : Fraction) (v : Bool)
    (h : (c.base.num,c.base.den,c.tailCap.num,c.tailCap.den,c.valid)=(b.num,b.den,t.num,t.den,v)) :
    c = {c with base:=b,tailCap:=t,valid:=v} := by
    rcases c with ⟨w,z,r,⟨bn,bd⟩,ts,⟨tn,td⟩,valid⟩
    rcases b with ⟨bn',bd'⟩
    rcases t with ⟨tn',td'⟩
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩
    rfl
  exact generic _ _ _ _ data
theorem packet_eq : WitegDyadicFast.fastTable 11621 53 (2^40) = packet := by rfl
theorem accepted : WitegNumericInstructions.test .ordinary 11621 0xf01f6badbf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28 = true := by
  change WitegDyadicSingle.run WitegSingleExceptions.filter 11621 53 .ordinary (2^40) 138838984771873601991546807199981226683448160672868436524039431219374700930729772706508170325115302117523510985959525330171 = true
  rw [WitegDyadicSingle.run,cfg_eq,packet_eq]
  decide +kernel
#print axioms cfg_eq
#print axioms packet_eq
#print axioms accepted
end StageParts11621
