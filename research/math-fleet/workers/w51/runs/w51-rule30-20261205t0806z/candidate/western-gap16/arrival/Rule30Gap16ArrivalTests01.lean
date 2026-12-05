import Rule30Gap16ArrivalAnchors06
namespace W51.Gap16Packed.ArrivalCertificate
open W51.Gap16Packed.Chain W51.Gap16Packed.Arrival

set_option maxRecDepth 64000 in
set_option maxHeartbeats 40000000 in
private theorem check_match0 : (lowMatch 87867 16 21999) (ticks cap 794 row28672)=true := by decide +kernel
theorem match0 : (lowMatch 87867 16 21999) (packed 87867 29466)=true :=
  transport (lowMatch 87867 16 21999) 29466 (ticks cap 794 row28672)
    (advanceFrom 28672 794 row28672 at28672) check_match0

set_option maxRecDepth 64000 in
set_option maxHeartbeats 40000000 in
private theorem check_match1 : (lowMatch 87867 16 38529) (ticks cap 266 row51200)=true := by decide +kernel
theorem match1 : (lowMatch 87867 16 38529) (packed 87867 51466)=true :=
  transport (lowMatch 87867 16 38529) 51466 (ticks cap 266 row51200)
    (advanceFrom 51200 266 row51200 at51200) check_match1

set_option maxRecDepth 64000 in
set_option maxHeartbeats 40000000 in
private theorem check_match2 : (lowMatch 87867 16 50905) (ticks cap 412 row67584)=true := by decide +kernel
theorem match2 : (lowMatch 87867 16 50905) (packed 87867 67996)=true :=
  transport (lowMatch 87867 16 50905) 67996 (ticks cap 412 row67584)
    (advanceFrom 67584 412 row67584 at67584) check_match2

set_option maxRecDepth 64000 in
set_option maxHeartbeats 40000000 in
private theorem check_match3 : (lowMatch 87867 16 60145) (ticks cap 500 row79872)=true := by decide +kernel
theorem match3 : (lowMatch 87867 16 60145) (packed 87867 80372)=true :=
  transport (lowMatch 87867 16 60145) 80372 (ticks cap 500 row79872)
    (advanceFrom 79872 500 row79872 at79872) check_match3

set_option maxRecDepth 64000 in
set_option maxHeartbeats 40000000 in
private theorem check_match4 : (lowMatch 87867 16 67130) (ticks cap 0 row89612)=true := by decide +kernel
theorem match4 : (lowMatch 87867 16 67130) (packed 87867 89612)=true :=
  transport (lowMatch 87867 16 67130) 89612 (ticks cap 0 row89612)
    (advanceFrom 89612 0 row89612 at89612) check_match4

set_option maxRecDepth 64000 in
set_option maxHeartbeats 40000000 in
private theorem check_match5 : (lowMatch 87867 16 72161) (ticks cap 841 row95756)=true := by decide +kernel
theorem match5 : (lowMatch 87867 16 72161) (packed 87867 96597)=true :=
  transport (lowMatch 87867 16 72161) 96597 (ticks cap 841 row95756)
    (advanceFrom 95756 841 row95756 at95756) check_match5

#print axioms match5
end W51.Gap16Packed.ArrivalCertificate
