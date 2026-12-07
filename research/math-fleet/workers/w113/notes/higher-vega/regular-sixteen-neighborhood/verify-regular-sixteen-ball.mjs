import {capacityVertices,fit,halves,centers,weights,neighbors,dot} from './regular-sixteen-box.mjs';
function run(t,p,expected) {
  const U=capacityVertices(t,p),H=halves.map(anchor=>U.map(q=>fit(q,anchor,p)));
  const N=H.map(Hs=>Hs.map(neighbors));
  let mx=-1,count=0,atBound=0,atBoundDiagonal=0;
  const denominator=8*(62*p)**2,orderedBoundTimes25=4*(62*p)**2;
  for(let i=0;i<U.length;i++)for(let j=0;j<=i;j++) {
    let v=0;
    for(let k=0;k<H.length;k++)v+=dot(H[k][i],N[k][j]);
    if(!Number.isSafeInteger(25*v)||25*v>orderedBoundTimes25)throw Error('failed real interpolation control');
    if(25*v===orderedBoundTimes25){atBound++;if(i===j)atBoundDiagonal++;}
    mx=Math.max(mx,v);count++;
  }
  if(U.length!==1081 || count!==584821 || mx!==expected)throw Error('census or direct arithmetic mismatch');
  return {transfer_units:[t,p],vertices:U.length,fitted_original_halves:H.length*U.length,unordered_mixed_controls:count,
    maximum_sum_ordered_mixed:mx,unordered_energy_bound:[mx,denominator],equal_threshold_pairs:atBound,equal_threshold_diagonals:atBoundDiagonal};
}
console.log(JSON.stringify({physical_mask:65535,total_weight:62,weighted_degree:21,original_weights:weights,
  base_endpoint_encodings:centers,closed_l1_radius:[344,5425],large:run(344,175,18835600),
  strict_l1_radius:[1,16],strict:run(31,16,157248)},null,2));
