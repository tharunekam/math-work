import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block43 : W51.TriplePlanes.blocksOK 10 20 28 688 16=true := by decide +kernel

theorem late43 : W51.TripleLate.range 688 16=true := by decide +kernel

#print axioms late43
#print axioms block43
end W51.TripleCertificates
