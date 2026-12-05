import Rule30Gap16ArrivalTests05
namespace W51.Gap16Packed.ArrivalCertificate
open W51.Gap16Packed.Chain W51.Gap16Packed.Arrival

set_option maxRecDepth 64000 in
set_option maxHeartbeats 40000000 in
private theorem check_match30 : (lowMatch 87867 16 87839) (ticks cap 808 row116496)=true := by decide +kernel
theorem match30 : (lowMatch 87867 16 87839) (packed 87867 117304)=true :=
  transport (lowMatch 87867 16 87839) 117304 (ticks cap 808 row116496)
    (advanceFrom 116496 808 row116496 at116496) check_match30

set_option maxRecDepth 64000 in
set_option maxHeartbeats 40000000 in
private theorem check_match31 : (lowMatch 87867 16 87841) (ticks cap 810 row116496)=true := by decide +kernel
theorem match31 : (lowMatch 87867 16 87841) (packed 87867 117306)=true :=
  transport (lowMatch 87867 16 87841) 117306 (ticks cap 810 row116496)
    (advanceFrom 116496 810 row116496 at116496) check_match31

set_option maxRecDepth 64000 in
set_option maxHeartbeats 40000000 in
private theorem check_match32 : (lowMatch 87867 16 87842) (ticks cap 812 row116496)=true := by decide +kernel
theorem match32 : (lowMatch 87867 16 87842) (packed 87867 117308)=true :=
  transport (lowMatch 87867 16 87842) 117308 (ticks cap 812 row116496)
    (advanceFrom 116496 812 row116496 at116496) check_match32

set_option maxRecDepth 64000 in
set_option maxHeartbeats 40000000 in
private theorem check_match33 : (lowMatch 87867 16 87845) (ticks cap 813 row116496)=true := by decide +kernel
theorem match33 : (lowMatch 87867 16 87845) (packed 87867 117309)=true :=
  transport (lowMatch 87867 16 87845) 117309 (ticks cap 813 row116496)
    (advanceFrom 116496 813 row116496 at116496) check_match33

set_option maxRecDepth 64000 in
set_option maxHeartbeats 40000000 in
private theorem check_match34 : (lowMatch 87867 16 87848) (ticks cap 816 row116496)=true := by decide +kernel
theorem match34 : (lowMatch 87867 16 87848) (packed 87867 117312)=true :=
  transport (lowMatch 87867 16 87848) 117312 (ticks cap 816 row116496)
    (advanceFrom 116496 816 row116496 at116496) check_match34

set_option maxRecDepth 64000 in
set_option maxHeartbeats 40000000 in
private theorem check_match35 : (lowMatch 87867 16 87852) (ticks cap 819 row116496)=true := by decide +kernel
theorem match35 : (lowMatch 87867 16 87852) (packed 87867 117315)=true :=
  transport (lowMatch 87867 16 87852) 117315 (ticks cap 819 row116496)
    (advanceFrom 116496 819 row116496 at116496) check_match35

#print axioms match35
end W51.Gap16Packed.ArrivalCertificate
