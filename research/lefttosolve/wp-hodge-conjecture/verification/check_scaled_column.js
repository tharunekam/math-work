// Exact integer checks for the rank-one projector closest to an affine query in CP^1.
// Q(t) interpolates the projectors of (1,1) and (1,i). Its unit Bloch direction is
// (a/c,b/c,0), with t=b/(a+b), a^2+b^2=c^2. For trace-one Hermitian projectors,
// minimizing squared Frobenius distance is equivalent to maximizing that dot product.
function verifyScaledColumn() {
  let directions = 0, comparisons = 0, scales = 0, equalities = 0, ties = 0;
  const parameters = new Set();
  // Real and imaginary coordinates in row-major order, over denominator 2e.
  const matrix = (u,v,w,e) => [e+w,0n,u,-v,u,v,e-w,0n];
  const frobeniusNumerator = (m,d,n,e) => m.reduce((sum,x,k) => sum+(x*e-n[k]*d)**2n,0n);
  const squares = z => z*z;
  const sign = z => z < 0n ? -1n : z > 0n ? 1n : 0n;
  const must = (condition, reason) => { if (!condition) throw Error(reason); };
  const gcd = (a,b) => b === 0n ? a : gcd(b,a % b);
  const rays = [[1n,0n,1n], [0n,1n,1n]];
  for (let p = 2n; p <= 16n; p++) {
    for (let q = 1n; q < p; q++) {
      const a=p*p-q*q, b=2n*p*q, c=p*p+q*q;
      rays.push([a,b,c],[b,a,c]);
    }
  }
  // Integral coordinates of rational points on the unit Bloch sphere.
  const competitors = [[0n,0n,1n,1n],[0n,0n,-1n,1n]];
  for (let d=1n; d<=3n; d++) {
    for (let u=-5n;u<=5n;u++) for (let v=-5n;v<=5n;v++) {
      competitors.push([2n*d*u,2n*d*v,d*d-u*u-v*v,d*d+u*u+v*v]);
    }
  }
  for (const [a,b,c] of rays) {
    const g=gcd(a,b), key=String(a/g)+"/"+String(b/g);
    if(parameters.has(key)) continue;
    parameters.add(key);
    must(c>0n && a+b>0n && a*a+b*b===c*c, "query normalization");
    directions++;
    const query = matrix(a,b,0n,a+b), queryDen=2n*(a+b);
    const nearest=matrix(a,b,0n,c), nearestDen=2n*c;
    const closestScore=frobeniusNumerator(query,queryDen,nearest,nearestDen);
    for (const scale of [-9n,-3n,-1n,0n,1n,4n,13n]) {
      // Common denominator 2c for the scaled real first entry and real and
      // imaginary parts of the off-diagonal first-column entry.
      const x=scale*nearest[0], y=scale*nearest[4], z=scale*nearest[5];
      must(x*x-y*y-z*z===0n, "nonzero three-coordinate polynomial relation");
      must(sign(x)===sign(scale), "signed real scale");
      scales++;
    }
    for (const [u,v,w,e] of [...competitors,[a,b,0n,c],[-a,-b,0n,c]]) {
      must(e>0n && u*u+v*v+w*w===e*e, "competitor on unit sphere");
      const improvement=c*e-a*u-b*v;
      // The gap equals a sum of three squares after multiplying by 2ce.
      must(2n*c*e*improvement===squares(a*e-c*u)+squares(b*e-c*v)+squares(c*w),
           "distance comparison identity");
      const competitorScore=frobeniusNumerator(query,queryDen,matrix(u,v,w,e),2n*e);
      const exactDifference=competitorScore*nearestDen**2n-closestScore*(2n*e)**2n;
      must(sign(improvement)===sign(exactDifference) && exactDifference>=0n,
           "direct Frobenius distance agrees with maximization");
      const same = a*e===c*u && b*e===c*v && w===0n;
      must((improvement===0n)===same, "unique minimizing projector");
      equalities+=Number(same);
      comparisons++;
    }
  }
  // At the midpoint of antipodal endpoints, the Bloch query is zero.
  // All projectors minimize; such a word lacks the uniqueness hypothesis.
  for (const [u,v,w,e] of competitors) {
    const numerator=frobeniusNumerator(matrix(0n,0n,0n,1n),2n,matrix(u,v,w,e),2n*e);
    must(2n*numerator===4n*(2n*e)**2n, "all exact squared distances equal one half");
    ties++;
  }
  return {query_directions:directions, exact_competitor_comparisons:comparisons,
          minimizing_equalities:equalities, signed_scale_relations:scales,
          tied_midpoint_competitors:ties};
}
if (typeof module !== "undefined" && require.main === module)
  process.stdout.write(JSON.stringify(verifyScaledColumn(), null, 2)+"\n");
