import Rule30Gap16ArrivalTests02
namespace W51.Gap16Packed.ArrivalCertificate
open W51.Gap16Packed.Chain W51.Gap16Packed.Arrival

set_option maxRecDepth 64000 in
set_option maxHeartbeats 40000000 in
private theorem check_match12 : (lowMatch 87867 16 85820) (ticks cap 913 row113656)=true := by decide +kernel
theorem match12 : (lowMatch 87867 16 85820) (packed 87867 114569)=true :=
  transport (lowMatch 87867 16 85820) 114569 (ticks cap 913 row113656)
    (advanceFrom 113656 913 row113656 at113656) check_match12

set_option maxRecDepth 64000 in
set_option maxHeartbeats 40000000 in
private theorem check_match13 : (lowMatch 87867 16 86340) (ticks cap 0 row115287)=true := by decide +kernel
theorem match13 : (lowMatch 87867 16 86340) (packed 87867 115287)=true :=
  transport (lowMatch 87867 16 86340) 115287 (ticks cap 0 row115287)
    (advanceFrom 115287 0 row115287 at115287) check_match13

set_option maxRecDepth 64000 in
set_option maxHeartbeats 40000000 in
private theorem check_match14 : (lowMatch 87867 16 86737) (ticks cap 520 row115287)=true := by decide +kernel
theorem match14 : (lowMatch 87867 16 86737) (packed 87867 115807)=true :=
  transport (lowMatch 87867 16 86737) 115807 (ticks cap 520 row115287)
    (advanceFrom 115287 520 row115287 at115287) check_match14

set_option maxRecDepth 64000 in
set_option maxHeartbeats 40000000 in
private theorem check_match15 : (lowMatch 87867 16 87029) (ticks cap 917 row115287)=true := by decide +kernel
theorem match15 : (lowMatch 87867 16 87029) (packed 87867 116204)=true :=
  transport (lowMatch 87867 16 87029) 116204 (ticks cap 917 row115287)
    (advanceFrom 115287 917 row115287 at115287) check_match15

set_option maxRecDepth 64000 in
set_option maxHeartbeats 40000000 in
private theorem check_match16 : (lowMatch 87867 16 87258) (ticks cap 0 row116496)=true := by decide +kernel
theorem match16 : (lowMatch 87867 16 87258) (packed 87867 116496)=true :=
  transport (lowMatch 87867 16 87258) 116496 (ticks cap 0 row116496)
    (advanceFrom 116496 0 row116496 at116496) check_match16

set_option maxRecDepth 64000 in
set_option maxHeartbeats 40000000 in
private theorem check_match17 : (lowMatch 87867 16 87412) (ticks cap 229 row116496)=true := by decide +kernel
theorem match17 : (lowMatch 87867 16 87412) (packed 87867 116725)=true :=
  transport (lowMatch 87867 16 87412) 116725 (ticks cap 229 row116496)
    (advanceFrom 116496 229 row116496 at116496) check_match17

#print axioms match17
end W51.Gap16Packed.ArrivalCertificate
