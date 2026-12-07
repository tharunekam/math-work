import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block63 : W51.TriplePlanes.blocksOK 10 20 28 1008 16=true := by decide +kernel

theorem late63 : W51.TripleLate.range 1008 16=true := by decide +kernel

#print axioms late63
#print axioms block63
end W51.TripleCertificates
