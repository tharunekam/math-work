# Physical endpoint pricing on signed Vega regions

The function `jointPhysicalPrice({vertices, neighborMasks, greedyPolicies, sharpPolicies})` searches for a single positive lottery of physical half policies on a finite ordered hull. The integer coordinates in each vertex are proportional to its capacity vector. A neighbor mask uses the same site order. The two initial policy seeds on a sharp pentagon may be obtained with `rootSharpPolicies` from `sharp-price-menu.mjs`.

The search begins with greedy selectors from already certified regions. It enumerates additional box vertices, prices assignments of these endpoints to the actual corners, and separates violated corner pairs. SciPy HiGHS solves the numerical pricing programs. A final rational reconstruction checks every pair with exact integer arithmetic. The original price-forest verifier independently reconstructs the hull from its signed forest path, the pull-apex order and every opposite facet.

On original support 24543, root 101 and successive facet rows 8, 43, 47, 45, the resulting 21 physical policies supply 1,239 boxed halves on 59 corners. The 1,770 pair inequalities include 24 exact equalities. The supplied input retains all 153 greedy seed choices used for this discovery. Both the original checker and the independent Python arithmetic checker reproduce the result.

From this directory, with Node and a Python installation providing SciPy, run the following commands. The final command uses the Python standard library.

```sh
node joint-physical-price.mjs joint-physical-example.json output.json
python3 -S check-explicit-hull.py joint-physical-example.json output.json
```
