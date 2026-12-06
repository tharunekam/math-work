# Count all period-p drivers on a translated block of seeds

Take any starting seed a, stride 2^e·m with m odd, and 2^(kp) consecutive progression indices. Test every encoded p-bit forcing word for k full periods, beginning at age e. A word with q white phases contributes exactly 2^(kq) initial seeds that avoid a witness at every black phase. Splitting by the last bit gives (2^k+1)^p total pairs. The all-white forcing contributes 2^(kp), leaving exactly (2^k+1)^p−2^(kp) nonwhite word–seed pairs.

This is an exact count over encoded words. The same seed can contribute several pairs, and a word can have a smaller least period. Subtracting the pair count from the block size gives a lower bound on seeds that furnish a witness for every nonzero p-bit word. The numerical replay checked 1,276,254 physical word–seed pairs. The result concerns finite translated blocks and leaves Hee-San’s universal finite-seed hypotheses open.
