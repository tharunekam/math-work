import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block61 : W51.TriplePlanes.blocksOK 10 20 28 976 16=true := by decide +kernel

theorem late61 : W51.TripleLate.range 976 16=true := by decide +kernel

#print axioms late61
#print axioms block61
end W51.TripleCertificates
