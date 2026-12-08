# The four additional one-parameter sextuples under the strict six-chord cutoff

The separate angular census in six-circular-smaller-palettes.json, key 6, contributes four six-chord one-parameter forms beyond the original eight-cutoff list. With six sites on the host circle and eight distances in total, charts 7,8,9,11 have upper bounds 15,15,16,15 respectively in a putative counterexample. Together with the five forms covered in six-joint-continuous-six-complete.md this covers all nine distinct six-chord continuous forms from the stricter cutoff. Degenerate finite host specializations and the lower-chord forms have their own cases.

Run `node verify_six_joint_coordinates.js --precheck --six-cutoff 7 8 9 11`. Charts 7 and 8 have a single three-projection line. After reserving four places on it under the five-collinear theorem the off-line bound is 11 in each chart. Chart 11 has no exceptional line and the full bound is 15. The initial chart-9 run alone gives an insufficient bound of 18. The two isolated top atoms are resolved as follows.

Chart 9 consists of {1,i,−1} and u{1,i,−1}. Its only exceptional axis has exponent/phase sum (1,2). Exactly two of 122 terminal atoms permit more than twelve off-line sites. Their equations for the doubled-parameter variable are 5z²−(4+3i)=0 and 5z²−(4−3i)=0, and the original ring rotation is u=z². All remaining atoms give order at most 12+4. The two rotations are equivalent by conjugation followed by a half turn, which preserves the original three-pin set. Taking the first and scaling by five gives

    (5,0),(0,5),(−5,0),(4,3),(−3,4),(−4,−3).

Their old squared palette is {10,20,50,80,90,100}. Any extra site off all reflection axes has distinct distances to the six pins, so at least four are old. Enumerating three labeled old distances recovers every such point by rational linear subtraction; the original quadratic equation is explicitly tested. For an axial noncentral site there is at least one old spoke, since two fresh circles about it meet the host circle in at most four sites. All chord perpendicular bisectors pass through the origin. For each of their ten primitive integral directions e, each pin A and old value h, solve |te−A|²=h:

    t = (A·e ± sqrt((A·e)²−|e|²(25−h)))/|e|².

Enumerate both real roots, along with the center and the original pins. Apply one common integer denominator to all Cartesian coordinates. Products of extracted squarefree radicals satisfy sqrt(a)sqrt(b)=g sqrt(ab/g²), g=gcd(a,b). Distinct squarefree monomials are independent over Q in their common real multiquadratic field, so coefficient maps compare true distances exactly. The checker does not discard other sites on the host circle.

Of 811 raw records, 459 are distinct, and 47 extra sites can individually coexist with all six pins under the eight-label limit. Checking all mutual edges yields 840 compatible subsets including the six pins. Five have order 14, the maximum. Thus the complete chart-9 upper bound is 16, even though its two top atoms themselves have order at most 14. Replay its independent exact arithmetic with `node six-cutoff-nine-exceptional-parameters.js`; the complete receipt is 4e2f90c556947fa3664475d41ee62ed1953ce817.
