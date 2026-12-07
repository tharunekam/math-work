'use strict';

// Independent finite checks for the phase-exclusion and shell-center calculations.
function verify() {
  function assert(ok, msg) { if (!ok) throw Error(msg); }
  const out = {phaseCensuses: [], algebraicCenterTriples: 0, analyticParameters: [], trackedRadices: [], goldenAlphabet: {}};
  // Split and merge closed intervals modulo one period. The finite complement
  // supplies a concrete phase, independent of the harmonic-sum upper bound.
  for (const [m, B] of [[1, 27], [2, 81]]) {
    const ell = Math.log(3) / m, Q = B ** 4;
    const intervals = [];
    function mod(z) { return z - Math.floor(z / ell) * ell; }
    for (let d = B; d < Q; d += B) {
      const l = mod(Math.log(d - 1)), w = Math.log((d + 1) / (d - 1));
      intervals.push([l, Math.min(ell, l + w)]);
      if (l + w > ell) intervals.push([0, l + w - ell]);
    }
    intervals.sort((u, v) => u[0] - v[0]);
    let end = 0, middle = 0, gap = 0, covered = 0;
    function testGap(l, r) {
      if (r - l > gap) { gap = r - l; middle = (r + l) / 2; }
    }
    for (const [l, r] of intervals) {
      testGap(end, l);
      if (r > end) { covered += r - Math.max(end, l); end = r; }
    }
    testGap(end, ell);
    assert(gap > 0 && covered < ell, 'there is an uncovered phase');
    // Independently check the distance from this phase to every center interval.
    let distance = ell;
    for (let d = B; d < Q; d += B) {
      const center = Math.log(d), nearest = Math.round((center-middle)/ell);
      for (let j = nearest - 1; j <= nearest + 1; j++) {
        const z = middle + j * ell;
        const dist = Math.max(Math.log(d-1)-z, z-Math.log(d+1), 0);
        distance = Math.min(distance, dist);
      }
    }
    assert(distance > gap * .499, 'phase midpoint clearance');
    out.phaseCensuses.push({m,B,digitDifferences:Q/B-1,clearance:distance});
  }
  for (let m = 1; m <= 32; m++) {
    // The basis vector whose index is n mod m has coefficient 3^floor(n/m).
    // Verify 1+a^u != a^v exactly, including both endpoints u=0 and v=3m.
    for (let u = 0; u < 3*m; u++) for (let v = u+1; v <= 3*m; v++) {
      const coeff = Array(m).fill(0);
      coeff[0]++;
      coeff[u % m] += 3 ** Math.floor(u / m);
      coeff[v % m] -= 3 ** Math.floor(v / m);
      assert(coeff.some(z => z !== 0), 'forbidden algebraic relation');
      out.algebraicCenterTriples++;
    }
  }
  for (const m of [1,2,4,16,64,256,1024,4096]) {
    const ell = Math.log(3)/m;
    let k = 1;
    while (4*(1+3*k*Math.log(3))/(3**k) >= ell/2) k++;
    out.analyticParameters.push({m,k});
  }
  for (const a of [Math.sqrt(2), (1+Math.sqrt(5))/2, Math.E**.17]) {
    const L = Math.floor(9/Math.log(a)), T=a**L;
    let err=0, maximum=0, branchErr=0, maxBranchErr=0;
    for (let j=0; j<20000; j++) {
      const radix=err<=0 ? Math.ceil(T) : Math.floor(T);
      err += Math.log(radix)-Math.log(T);
      maximum=Math.max(maximum,Math.abs(err));
      assert(Math.abs(err)<=2/T, 'tracked logarithmic radix');
      const target=radix**(2/3)*((j+101)/(j+100))**17;
      const branch=branchErr<=0?Math.ceil(target):Math.floor(target);
      branchErr+=Math.log(branch/target);
      maxBranchErr=Math.max(maxBranchErr,Math.abs(branchErr));
      assert(Math.abs(branchErr)<.01 && branch<=radix,'tracked endpoint branching');
    }
    out.trackedRadices.push({a,T,maximum,maxBranchErr});
  }
  // Work in Z[phi], phi^2=phi+1, testing the resonant golden-ratio weight phi-1.
  const phi=(1+Math.sqrt(5))/2, star=1-phi;
  const S=[];
  for (let u=-8;u<=8;u++) for (let v=-8;v<=8;v++) {
    const x=u+v*phi, conjugate=u+v*star;
    if (x>=0 && x<=7 && Math.abs(conjugate)<=2)
      S.push({u,v,x});
  }
  const classes=new Map(), P=256;
  function spheres(depth, normU, normV, x, coordinates) {
    if (!depth) {
      const key=normU+','+normV;
      if(!classes.has(key)) classes.set(key,[]);
      classes.get(key).push({x,coordinates});
      return;
    }
    for(const w of S) spheres(depth-1,normU+w.u*w.u+w.v*w.v,
      normV+2*w.u*w.v+w.v*w.v,P*x+w.x,[...coordinates,w]);
  }
  spheres(3,0,0,0,[]);
  const sphere=Array.from(classes.values()).reduce((x,y)=>x.length>=y.length?x:y);
  const lambda=phi-1, round=sphere.map(x=>Math.round(256*x.x));
  let triples=0, least=Infinity;
  for(let i=0;i<sphere.length;i++) for(let j=0;j<sphere.length;j++)
    for(let k=0;k<sphere.length;k++) {
      if(i===j&&j===k) continue;
      // Lambda*(u+v phi)=(-u+v)+u phi and 1-lambda=2-phi.
      const same=sphere[i].coordinates.every((x,n)=>{
        const y=sphere[j].coordinates[n], z=sphere[k].coordinates[n];
        return -x.u+x.v+2*y.u-y.v-z.u===0 && x.u+y.v-y.u-z.v===0;
      });
      assert(!same,'algebraic sphere has a nonzero coordinate');
      const err=Math.abs(lambda*round[i]+(1-lambda)*round[j]-round[k]);
      least=Math.min(least,err); triples++;
      assert(err>=4,'rounded algebraic digit gap');
    }
  out.goldenAlphabet={subdigits:S.length,sphere:sphere.length,triples,least};
  return out;
}
if (typeof module !== 'undefined' && require.main === module)
  console.log(JSON.stringify(verify()));
