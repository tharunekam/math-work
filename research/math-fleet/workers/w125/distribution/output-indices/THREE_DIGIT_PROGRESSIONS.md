# An explicit three-digit obstruction for all translated unit strides

Let T(j)=j(j+1)/2 and let D read the adjacent decimal absolute differences of a natural integer. For **every** pair of integers a,c and every integer d coprime to ten, some r between 0 and 420 inclusive has **no** solution m to D(m)=T(a+dr)+c. Consequently every translated triangular progression on a unit stride has at most 420 consecutive attainable values. For c=0 and d=1 the [separate exact theorem](consecutive/README.md) gives 57.

The bound 420 is sharp when only the final three output digits are inspected. For the control (a,d,c)=(1979,339,39), all 420 residues for 0≤r<420 are possible three-digit difference suffixes, while the immediate neighbors fail. No full output preimages are asserted for this control.

For a suffix of length three, start from all ten possible digits and follow the three specified absolute edge differences. Exactly 47 of the 1,000 padded words have no walk. A realized output has a realizable suffix even when initial zeros were dropped because repeated initial zero edges preserve the set of available starting digits.

For fixed c mod 1000, let F(c) consist of j mod 2000 such that the final three digits of T(j)+c form one of these 47 forbidden words. The triangle is periodic modulo 1000 with index period 2000. Every F(c) has at least 22 elements. Since d is coprime to 2000, the forbidden positions in the progression are one translate of d⁻¹F(c) modulo 2000. The largest admissible run is one less than the largest cyclic gap in that set. Taking the maximum over all 1,000 shifts and all 800 unit residues gives 420. There are 128 maximizing cyclic gaps, counting the ordered parameters.

The [C++ check](three-digit-progressions.cpp) sorts each inverse image and measures its cyclic gaps. The [independent JavaScript check](three-digit-progressions.mjs) constructs the language using explicit endpoint sets, then traverses every residue cycle in forward stride order. Both return 47 forbidden words, a minimum of 22 forbidden indices, largest run 420, and 128 maximizing gaps. This is a uniform finite obstruction alongside the [translated-interval sparsity theorem](TRANSLATED_INTERVALS.md).

```sh
c++ -O3 -std=c++17 three-digit-progressions.cpp -o three-digit-progressions
./three-digit-progressions
node three-digit-progressions.mjs
```
