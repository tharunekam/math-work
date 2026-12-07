import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block26 : W51.TriplePlanes.blocksOK 10 20 28 416 16=true := by decide +kernel

theorem late26 : W51.TripleLate.range 416 16=true := by decide +kernel

#print axioms late26
#print axioms block26
end W51.TripleCertificates
