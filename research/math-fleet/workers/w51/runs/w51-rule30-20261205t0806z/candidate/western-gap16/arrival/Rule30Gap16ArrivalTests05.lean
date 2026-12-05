import Rule30Gap16ArrivalTests04
namespace W51.Gap16Packed.ArrivalCertificate
open W51.Gap16Packed.Chain W51.Gap16Packed.Arrival

set_option maxRecDepth 64000 in
set_option maxHeartbeats 40000000 in
private theorem check_match24 : (lowMatch 87867 16 87796) (ticks cap 742 row116496)=true := by decide +kernel
theorem match24 : (lowMatch 87867 16 87796) (packed 87867 117238)=true :=
  transport (lowMatch 87867 16 87796) 117238 (ticks cap 742 row116496)
    (advanceFrom 116496 742 row116496 at116496) check_match24

set_option maxRecDepth 64000 in
set_option maxHeartbeats 40000000 in
private theorem check_match25 : (lowMatch 87867 16 87817) (ticks cap 767 row116496)=true := by decide +kernel
theorem match25 : (lowMatch 87867 16 87817) (packed 87867 117263)=true :=
  transport (lowMatch 87867 16 87817) 117263 (ticks cap 767 row116496)
    (advanceFrom 116496 767 row116496 at116496) check_match25

set_option maxRecDepth 64000 in
set_option maxHeartbeats 40000000 in
private theorem check_match26 : (lowMatch 87867 16 87825) (ticks cap 788 row116496)=true := by decide +kernel
theorem match26 : (lowMatch 87867 16 87825) (packed 87867 117284)=true :=
  transport (lowMatch 87867 16 87825) 117284 (ticks cap 788 row116496)
    (advanceFrom 116496 788 row116496 at116496) check_match26

set_option maxRecDepth 64000 in
set_option maxHeartbeats 40000000 in
private theorem check_match27 : (lowMatch 87867 16 87829) (ticks cap 796 row116496)=true := by decide +kernel
theorem match27 : (lowMatch 87867 16 87829) (packed 87867 117292)=true :=
  transport (lowMatch 87867 16 87829) 117292 (ticks cap 796 row116496)
    (advanceFrom 116496 796 row116496 at116496) check_match27

set_option maxRecDepth 64000 in
set_option maxHeartbeats 40000000 in
private theorem check_match28 : (lowMatch 87867 16 87833) (ticks cap 800 row116496)=true := by decide +kernel
theorem match28 : (lowMatch 87867 16 87833) (packed 87867 117296)=true :=
  transport (lowMatch 87867 16 87833) 117296 (ticks cap 800 row116496)
    (advanceFrom 116496 800 row116496 at116496) check_match28

set_option maxRecDepth 64000 in
set_option maxHeartbeats 40000000 in
private theorem check_match29 : (lowMatch 87867 16 87837) (ticks cap 804 row116496)=true := by decide +kernel
theorem match29 : (lowMatch 87867 16 87837) (packed 87867 117300)=true :=
  transport (lowMatch 87867 16 87837) 117300 (ticks cap 804 row116496)
    (advanceFrom 116496 804 row116496 at116496) check_match29

#print axioms match29
end W51.Gap16Packed.ArrivalCertificate
