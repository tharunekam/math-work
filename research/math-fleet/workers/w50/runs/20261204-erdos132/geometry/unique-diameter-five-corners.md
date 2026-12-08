# Unique diameters on small outer hulls

For a planar n-set of at least five sites with a unique diameter and at most five convex-hull corners there are two rare distances. If h=5, the argument below gives a third-largest length of multiplicity at most 17 whenever the second length is abundant. For h=4 its bound is 12. All sizes n≥17 are thus covered by the direct argument, with the previously classified lower orders supplying the rest.

In fact, for any h≥3 and at least three distance levels, under a unique diameter and an abundant second length d, the third length e satisfies

  m_e ≤ 2h+4+\binom{h}{2}-(h+2)
      = (h²+h+4)/2.

The [unique-diameter saturation theorem](https://github.com/tharunekam/math-work/commit/a7bf42f207678eebbc216f0769224b7bd5782234) puts every noncorner on exactly one of two circles of radius d about the diameter endpoints. A hull pin sees at most two noncorners at radius e by the [middle-contact argument](https://github.com/tharunekam/math-work/commit/f081c79a139cf4521c0844d75710e23dbcfbbe83). Any e-pair within the noncorners is a diameter there and both ends are among at most four sites (the two angular extremes of each circle group). These give at most four pairs by the diameter bound. Finally, exactly h+1 hull pairs have length d and one more has length D, leaving at most binom(h,2)−h−2 for e. This proves the formula. In particular a four-corner hull does not require a parallelogram hypothesis in the unique-diameter case.

The lower-order argument through n=16 uses published few-distance classifications through six lengths and Amit–Claude's preprint for the seven-distance extremizers; those dependencies for n=15,16 are ordinary geometry, with native classification transfer incomplete. For h=4 only the general range through n=11 is needed. No native grade of this complete hull theorem is claimed. [Small-order transfers and references](https://github.com/tharunekam/math-work/commit/6ba96335b3610c1bc638a2f08477b5cb4ace750a).
