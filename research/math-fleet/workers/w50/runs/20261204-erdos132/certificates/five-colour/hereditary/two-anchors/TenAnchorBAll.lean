import TenAnchorBPage00
import TenAnchorBPage01
import TenAnchorBPage02
import TenAnchorBPage03
import TenAnchorBPage04
import TenAnchorBPage05
import TenAnchorBPage06
import TenAnchorBPage07
import TenAnchorBPage08
import TenAnchorBPage09
import TenAnchorBPage10
import TenAnchorBPage11
import TenAnchorBPage12
import TenAnchorBPage13
import TenAnchorBPage14

namespace Erdos132.AnchoredDeck.TenAnchorB

theorem universal {a b h : Nat} (ha : a∈old) (hb : b∈old)
    (shared : prefixCard a = prefixCard b) (ordered : signature a 4 < signature b 4)
    (hue : h<5) (faces : ∀ i, i<6 → deletion (join a b h) i ∈ old) : join a b h ∈ fresh := by
  simp only [old,List.mem_append] at ha
  rcases ha with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14
  · exact verified_pair page00 h0 hb shared ordered hue faces
  · exact verified_pair page01 h1 hb shared ordered hue faces
  · exact verified_pair page02 h2 hb shared ordered hue faces
  · exact verified_pair page03 h3 hb shared ordered hue faces
  · exact verified_pair page04 h4 hb shared ordered hue faces
  · exact verified_pair page05 h5 hb shared ordered hue faces
  · exact verified_pair page06 h6 hb shared ordered hue faces
  · exact verified_pair page07 h7 hb shared ordered hue faces
  · exact verified_pair page08 h8 hb shared ordered hue faces
  · exact verified_pair page09 h9 hb shared ordered hue faces
  · exact verified_pair page10 h10 hb shared ordered hue faces
  · exact verified_pair page11 h11 hb shared ordered hue faces
  · exact verified_pair page12 h12 hb shared ordered hue faces
  · exact verified_pair page13 h13 hb shared ordered hue faces
  · exact verified_pair page14 h14 hb shared ordered hue faces

end Erdos132.AnchoredDeck.TenAnchorB
#print axioms Erdos132.AnchoredDeck.TenAnchorB.universal
