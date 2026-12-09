# Weight-37 solid: tangent-plus-singleton footprint impossible by quadratic coloring

Scope: the regular elementary-abelian ternary translation model at (2187,3,27). This is a mathematical obstruction, not a solution of unrestricted MO 460505. Inputs: WEIGHT-37-SOLID-OVOID.md (b12a4bd7e878bdc394c2650b41ca72989d6c6306), WEIGHT-37-NO-TWO-TANGENT-HOSTS.md (f205f47637062db32c6cc366897e03c4fb5f2ad0) and the ten-cap classification in NO-WEIGHT-38-TANGENT-MARGINALS.md (a852315280262cb2c6b78527502c77fbd6be271a).

**Theorem.** In a weight-37 solid with b=14,c=95,d=0 the crossing lines cannot comprise thirteen secants and one tangent. If all fourteen crossing lines are secants, the two unused nonshort points must have opposite quadratic signs. The only remaining dimension/footprint types are (b,p,q,d)=(14,0,0,0),(14,0,1,0),(15,0,0,3), with p,q the numbers of tangent and external crossing lines.

Use the previously classified ten-cap, in four-dimensional coordinates,
1000 0100 0010 0001 0111 1011 1102 1120 1212 1221.
Let Q(x)=2*x1*x2+x1*x3+x1*x4+x2*x3+x2*x4+x3*x4 over F3. Direct enumeration of the 40 normalized projective representatives gives exactly the displayed ten zeros, fifteen directions of value 1 and fifteen of value 2. The associated bilinear form is B(x,y)=Q(x+y)-Q(x)-Q(y). For independent isotropic vectors s,t in the ten-cap, B(s,t) is nonzero since otherwise their entire line would be isotropic, contradicting the cap property. The other two points of their secant are [s+t],[s-t], with opposite nonzero Q-values. Quadratic sign is well-defined projectively over F3 since (-1)^2=1.

For a tangent line through a unique isotropic [s], write the other three directions as [t],[t+s],[t-s]. Their Q-values are Q(t), Q(t)+B(s,t), Q(t)-B(s,t). If B(s,t) were nonzero then one would vanish, giving a second isotropic direction on the tangent; hence B(s,t)=0 and the three nonshorts have the same sign.

Every nonshort is in exactly one host. Thus thirteen selected secants consume thirteen of each sign; a tangent requires three of one sign but only two of each remain. Contradiction. Similarly fourteen selected secants leave exactly one nonshort of each sign. An external line contains two of each sign: the sum of Q-values at representatives s,t,s+t,s-t is zero modulo three, forcing two of each among four nonzero F3 values. This leaves the external-line type possible by this test.

An independent exact footprint count confirms no thirteen-edge matching complementary to any of the forty tangent footprints and a singleton. It counts 288 perfect secant-footprint matchings, 24 matchings per external line, and 0,72,96 matchings after deleting an unordered pair of nonshort points (210,180,45 pairs respectively). These positive counts are local only. No owned search range is changed, no Lean acceptance or root proof claimed.
