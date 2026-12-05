import Rule30Gap16ArrivalTests01
namespace W51.Gap16Packed.ArrivalCertificate
open W51.Gap16Packed.Chain W51.Gap16Packed.Arrival

set_option maxRecDepth 64000 in
set_option maxHeartbeats 40000000 in
private theorem check_match6 : (lowMatch 87867 16 76009) (ticks cap 0 row101628)=true := by decide +kernel
theorem match6 : (lowMatch 87867 16 76009) (packed 87867 101628)=true :=
  transport (lowMatch 87867 16 76009) 101628 (ticks cap 0 row101628)
    (advanceFrom 101628 0 row101628 at101628) check_match6

set_option maxRecDepth 64000 in
set_option maxHeartbeats 40000000 in
private theorem check_match7 : (lowMatch 87867 16 78967) (ticks cap 0 row105476)=true := by decide +kernel
theorem match7 : (lowMatch 87867 16 78967) (packed 87867 105476)=true :=
  transport (lowMatch 87867 16 78967) 105476 (ticks cap 0 row105476)
    (advanceFrom 105476 0 row105476 at105476) check_match7

set_option maxRecDepth 64000 in
set_option maxHeartbeats 40000000 in
private theorem check_match8 : (lowMatch 87867 16 81215) (ticks cap 910 row107524)=true := by decide +kernel
theorem match8 : (lowMatch 87867 16 81215) (packed 87867 108434)=true :=
  transport (lowMatch 87867 16 81215) 108434 (ticks cap 910 row107524)
    (advanceFrom 107524 910 row107524 at107524) check_match8

set_option maxRecDepth 64000 in
set_option maxHeartbeats 40000000 in
private theorem check_match9 : (lowMatch 87867 16 82955) (ticks cap 90 state54)=true := by decide +kernel
theorem match9 : (lowMatch 87867 16 82955) (packed 87867 110682)=true :=
  transport (lowMatch 87867 16 82955) 110682 (ticks cap 90 state54)
    (advanceFrom 110592 90 state54 end54) check_match9

set_option maxRecDepth 64000 in
set_option maxHeartbeats 40000000 in
private theorem check_match10 : (lowMatch 87867 16 84189) (ticks cap 0 row112422)=true := by decide +kernel
theorem match10 : (lowMatch 87867 16 84189) (packed 87867 112422)=true :=
  transport (lowMatch 87867 16 84189) 112422 (ticks cap 0 row112422)
    (advanceFrom 112422 0 row112422 at112422) check_match10

set_option maxRecDepth 64000 in
set_option maxHeartbeats 40000000 in
private theorem check_match11 : (lowMatch 87867 16 85102) (ticks cap 0 row113656)=true := by decide +kernel
theorem match11 : (lowMatch 87867 16 85102) (packed 87867 113656)=true :=
  transport (lowMatch 87867 16 85102) 113656 (ticks cap 0 row113656)
    (advanceFrom 113656 0 row113656 at113656) check_match11

#print axioms match11
end W51.Gap16Packed.ArrivalCertificate
