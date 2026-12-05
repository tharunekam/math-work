// Exact integer replay of the signature count for finite complex templates.
// A unit phase is (U+iV)/H. All comparisons use the same integer denominator.
function verifyRotationSignature() {
  const points = [[0,0], [1,0], [0,1], [-1,0], [1,1], [2,-1]];
  const templates = Array.from({length: 2 ** points.length}, (_, mask) =>
    points.filter((_, index) => mask & (1 << index)));
  const totals = {template_pairs: 0, sampled_placements: 0, sampled_generic: 0,
    sampled_exceptional: 0, sampled_distinct_signatures: 0,
    coordinate_signature_evaluations: 0, maximum_first_generic_parameter: 0,
    nontrivial_persistent_collisions: 0, empty_cross_templates: 0};
  function signature(a, b) {
    return [a[0]**2+a[1]**2+b[0]**2+b[1]**2,
      a[0]*b[0]+a[1]*b[1], a[0]*b[1]-a[1]*b[0]];
  }
  const demand = (truth, label) => { if (!truth) throw Error(label); };
  for (const A of templates) for (const B of templates) {
    totals.template_pairs++;
    const edges = A.flatMap(a => B.map(b => ({a,b,s:signature(a,b)})));
    const keys = [...new Map(edges.map(e => [e.s.join(','),e.s])).values()];
    totals.nontrivial_persistent_collisions += Number(keys.length < edges.length);
    totals.empty_cross_templates += Number(edges.length === 0);
    let first = null;
    const bound = 2*keys.length*Math.max(keys.length-1,0);
    for (let k = 0; k <= 16 || first === null; ++k) {
      demand(k <= 16 || k <= bound, 'generic phase failed finite-search bound');
      const U = 1-k*k, V = 2*k, H = 1+k*k;
      demand(U*U+V*V === H*H, 'not a unit phase');
      const actual = new Set();
      for (const {a,b,s} of edges) {
        const x = H*a[0]-U*b[0]+V*b[1];
        const y = H*a[1]-V*b[0]-U*b[1];
        const length = x*x+y*y;
        const numerator = H*(H*s[0]-2*(U*s[1]-V*s[2]));
        demand(Number.isSafeInteger(length) && Number.isSafeInteger(numerator),
          'integer precision exceeded');
        demand(length === numerator, 'Cartesian squared distance mismatch');
        actual.add(length);
        totals.coordinate_signature_evaluations++;
      }
      let exceptional = false;
      for (let i=0; i<keys.length && !exceptional; ++i)
        for (let j=0; j<i; ++j) {
          const s=keys[i], t=keys[j];
          if (H*(s[0]-t[0]) === 2*(U*(s[1]-t[1])-V*(s[2]-t[2]))) {
            exceptional = true;
            break;
          }
        }
      demand(actual.size <= keys.length, 'impossible overshoot');
      demand(exceptional === (actual.size < keys.length), 'exception locus mismatch');
      if (!exceptional && first === null) first=k;
      if (k<=16) {
        totals.sampled_placements++;
        totals.sampled_distinct_signatures+=keys.length;
        totals[exceptional ? 'sampled_exceptional' : 'sampled_generic']++;
      }
    }
    demand(first<=bound, 'first good rational phase exceeds theorem bound');
    totals.maximum_first_generic_parameter=Math.max(totals.maximum_first_generic_parameter,first);
  }
  return {method:'integer Cartesian and signature calculations at rational unit phases',
    points, phase_parameters:[0,16], ...totals};
}
console.log(JSON.stringify(verifyRotationSignature(), null, 2));
