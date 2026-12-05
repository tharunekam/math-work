import Rule30Gap16ArrivalTests03
namespace W51.Gap16Packed.ArrivalCertificate
open W51.Gap16Packed.Chain W51.Gap16Packed.Arrival

set_option maxRecDepth 64000 in
set_option maxHeartbeats 40000000 in
private theorem check_match18 : (lowMatch 87867 16 87517) (ticks cap 383 row116496)=true := by decide +kernel
theorem match18 : (lowMatch 87867 16 87517) (packed 87867 116879)=true :=
  transport (lowMatch 87867 16 87517) 116879 (ticks cap 383 row116496)
    (advanceFrom 116496 383 row116496 at116496) check_match18

set_option maxRecDepth 64000 in
set_option maxHeartbeats 40000000 in
private theorem check_match19 : (lowMatch 87867 16 87595) (ticks cap 488 row116496)=true := by decide +kernel
theorem match19 : (lowMatch 87867 16 87595) (packed 87867 116984)=true :=
  transport (lowMatch 87867 16 87595) 116984 (ticks cap 488 row116496)
    (advanceFrom 116496 488 row116496 at116496) check_match19

set_option maxRecDepth 64000 in
set_option maxHeartbeats 40000000 in
private theorem check_match20 : (lowMatch 87867 16 87656) (ticks cap 566 row116496)=true := by decide +kernel
theorem match20 : (lowMatch 87867 16 87656) (packed 87867 117062)=true :=
  transport (lowMatch 87867 16 87656) 117062 (ticks cap 566 row116496)
    (advanceFrom 116496 566 row116496 at116496) check_match20

set_option maxRecDepth 64000 in
set_option maxHeartbeats 40000000 in
private theorem check_match21 : (lowMatch 87867 16 87712) (ticks cap 627 row116496)=true := by decide +kernel
theorem match21 : (lowMatch 87867 16 87712) (packed 87867 117123)=true :=
  transport (lowMatch 87867 16 87712) 117123 (ticks cap 627 row116496)
    (advanceFrom 116496 627 row116496 at116496) check_match21

set_option maxRecDepth 64000 in
set_option maxHeartbeats 40000000 in
private theorem check_match22 : (lowMatch 87867 16 87745) (ticks cap 683 row116496)=true := by decide +kernel
theorem match22 : (lowMatch 87867 16 87745) (packed 87867 117179)=true :=
  transport (lowMatch 87867 16 87745) 117179 (ticks cap 683 row116496)
    (advanceFrom 116496 683 row116496 at116496) check_match22

set_option maxRecDepth 64000 in
set_option maxHeartbeats 40000000 in
private theorem check_match23 : (lowMatch 87867 16 87771) (ticks cap 716 row116496)=true := by decide +kernel
theorem match23 : (lowMatch 87867 16 87771) (packed 87867 117212)=true :=
  transport (lowMatch 87867 16 87771) 117212 (ticks cap 716 row116496)
    (advanceFrom 116496 716 row116496 at116496) check_match23

#print axioms match23
end W51.Gap16Packed.ArrivalCertificate
