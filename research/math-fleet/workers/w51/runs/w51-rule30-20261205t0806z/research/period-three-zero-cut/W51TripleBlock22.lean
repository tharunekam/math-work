import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block22 : W51.TriplePlanes.blocksOK 10 20 28 352 16=true := by decide +kernel

theorem late22 : W51.TripleLate.range 352 16=true := by decide +kernel

#print axioms late22
#print axioms block22
end W51.TripleCertificates
