# Six rational marks in a dual DKMS family

The construction starts with the explicit [2]R one-parameter triple of Dujella, Kazalicki, Mikić and Szikszai, then selects an infinite elliptic coset of parameters for which a sixth rational mark exists. The six inputs in this note are 0,a,b,c,−abc,τa before changing projective coordinates. The projective tests allow each of the four branch poles, every affine origin in the surviving divisor lattice, and either orientation. The original MO511399 problem requires six positive integer inputs.

Nine source parameters came from all eight listed auxiliary torsion translates of mG, with 1≤m≤9, retaining a positive square value of X/7 and identifying t with its reciprocal. Directly testing four odd rotations j=3,5,7,9 gave 36 verified six-mark dual models. Only t=3,j=9 passed the necessary real-width test. The gcd bound on its possible affine scales failed. Seven models with dual coefficient numerators and denominators at most 400 bits supplied exact group searches at signed L1 radius two, using known marks, available halves and all four rational two-torsion points. Across these seven there were 1,197 abscissae and zero edges in the necessary pair-normalization graph.

The two notes state the algebraic identities and justify the further effective bound that covers every odd j on each of the same nine source fibers, including all j outside the finite pilot. The 21 exceptional odd j are retained in the result files. Independent review of the determinant/gcd estimate, orbit-gap formula and fixed-pole width estimate confirmed those arguments. The computation used exact rational arithmetic with SymPy, Python integers and Node BigInt. The present packet claims no solution of MO511399. A proposed finiteness result as t and j both vary is outside its certified results.

## Reproduction

Run from this folder with its sibling strong-pair, campbell and earlier literature helpers present. The source manifest in the strong-pair packet is 16063f61c2a2a9257dd8ff470d0f105c0f269922237efe3b702838f04692f245. Required prior sources are strong-pair/strong.py, strong-pair/group.cjs, campbell/shape.py, campbell/contact.py and ../published-dn.cjs (relative to this folder's parent for the two sibling directories).

```sh
python -B construct.py 9 4 400 > result.json
node ../strong-pair/group.cjs 2 ../strong-dual/group-input.json > group-radius2.jsonl
python -B descent.py > descent.json
python -B replay_all.py > all-multiples-full.jsonl
```

The generated group-input.json is a disposable helper. The complete nine rows in all-multiples-full.jsonl include every exact height, critical value and width certificate. The all-multiples.json report shows all details for t=3,31 and a SHA-256 pointer to each subsequent raw row. The two effective certificate scripts can be reused independently of the optional group search.
