import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block06 : W51.TriplePlanes.blocksOK 10 20 28 96 16=true := by decide +kernel

theorem late06 : W51.TripleLate.range 96 16=true := by decide +kernel

#print axioms late06
#print axioms block06
end W51.TripleCertificates
