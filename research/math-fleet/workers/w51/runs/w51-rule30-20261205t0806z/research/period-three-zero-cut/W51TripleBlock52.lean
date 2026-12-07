import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block52 : W51.TriplePlanes.blocksOK 10 20 28 832 16=true := by decide +kernel

theorem late52 : W51.TripleLate.range 832 16=true := by decide +kernel

#print axioms late52
#print axioms block52
end W51.TripleCertificates
