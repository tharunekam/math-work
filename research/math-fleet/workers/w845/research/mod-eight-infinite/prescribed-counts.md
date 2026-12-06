# Independent sign prescriptions in the modulus-eight construction

All 217 blocks in the original 10,080-degree certificate still cover their full groups after **1,954 generators are removed per period**. Of these, 1,769 correspond to raw signs and 185 to target signs. The raw counts for weights 1 through 9 are 177, 179, 182, 198, 197, 209, 203, 214 and 210. The exact sites are in prescribed-signs.json, indexed by weighted degree. Its channel zero is the target.

One may prescribe every removed bit arbitrarily and independently in every period. Its known contribution only translates the right side of its block. The retained generators supply any right side. This works with the even shifts in mod-eight-infinite.md. A prescribed target sign selects the corresponding odd residue after subtracting the shift.

With zero shifts there are signings in which **all nine raw rows and the modular output are simultaneously non-eventually-periodic**. In each channel choose any one prescribed position and use a negative sign precisely on the positive-square period indices. Its infinitely many negative entries have unbounded gaps. Eventual periodicity of a raw row would give eventual periodicity of this arithmetic subsequence of its multiplicities, since every weight divides 10,080. The same argument applies to the selected target site.

The family has at least \(2^{185k}\) distinct modular output words and at least \(2^{1769k}\) distinct raw assignments through any \(k\) complete periods. All members have the common initial seed, which first leaves integer height one at degree 12.

Run the independent binary complement-diagram checker on the prescribed list:

~~~sh
node verify-prescribed.js seed124.json periodic-tiling.json prescribed-signs.json
~~~

The accompanying verify-mod-eight.js adds an optional generator-omission set in the block routine. Its original verification command still works. All 217 checks passed simultaneously, with a maximum of 102,901 binary diagram nodes before local cleanup.