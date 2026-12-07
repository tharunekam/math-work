import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block37 : W51.TriplePlanes.blocksOK 10 20 28 592 16=true := by decide +kernel

theorem late37 : W51.TripleLate.range 592 16=true := by decide +kernel

#print axioms late37
#print axioms block37
end W51.TripleCertificates
