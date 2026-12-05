import Rule30Gap16ArrivalTests06
namespace W51.Gap16Packed.ArrivalCertificate
open W51.Gap16Packed.Chain W51.Gap16Packed.Arrival

set_option maxRecDepth 64000 in
set_option maxHeartbeats 40000000 in
private theorem check_match36 : (lowMatch 87867 16 87858) (ticks cap 823 row116496)=true := by decide +kernel
theorem match36 : (lowMatch 87867 16 87858) (packed 87867 117319)=true :=
  transport (lowMatch 87867 16 87858) 117319 (ticks cap 823 row116496)
    (advanceFrom 116496 823 row116496 at116496) check_match36

set_option maxRecDepth 64000 in
set_option maxHeartbeats 40000000 in
private theorem check_match37 : (lowMatch 87867 16 87866) (ticks cap 1 state58)=true := by decide +kernel
theorem match37 : (lowMatch 87867 16 87866) (packed 87867 117325)=true :=
  transport (lowMatch 87867 16 87866) 117325 (ticks cap 1 state58)
    (advanceFrom 117324 1 state58 end58) check_match37

set_option maxRecDepth 64000 in
set_option maxHeartbeats 40000000 in
private theorem check_predecessor : (differs 87867 16 87843) (ticks cap 812 row116496)=true := by decide +kernel
theorem predecessor : (differs 87867 16 87843) (packed 87867 117308)=true :=
  transport (differs 87867 16 87843) 117308 (ticks cap 812 row116496)
    (advanceFrom 116496 812 row116496 at116496) check_predecessor

#print axioms predecessor
end W51.Gap16Packed.ArrivalCertificate
