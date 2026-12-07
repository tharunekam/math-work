import {capacityVertices,fit,sum,dot,neighbors,weights} from './regular-sixteen-box.mjs';
const table=[[3384,13,4,5],[10552,10,4,1],[12807,10,4,6],[27196,-1,0,1],[27361,1,2,1],[27376,-1,0,2],[38204,-1,0,1],[38369,1,2,3]];
const U=capacityVertices(2,1),halves=table.map(([mask,pivot,r])=>weights.map((v,i)=>(mask>>i)&1?v:i===pivot?r:0));
if(U.length!==997 || halves.some(h=>sum(h)!==31||h.some((v,i)=>v<0||v>weights[i])))throw Error('incorrect exact source');
const H=halves.map(x=>U.map(q=>fit(q,x,1))),B=H.map(h=>h.map(neighbors));
const total=table.reduce((s,q)=>s+q[3],0);
let maximum=-1,pairs=0;
for(let i=0;i<U.length;i++)for(let j=0;j<=i;j++){
  let raw=0;
  for(let k=0;k<table.length;k++)raw+=table[k][3]*dot(H[k][i],B[k][j]);
  if(!Number.isSafeInteger(raw)||25*raw>=total*62**2)throw Error('failed strict original coefficient');
  maximum=Math.max(maximum,raw);
  pairs++;
}
if(pairs!==497503||maximum!==3074||total!==20)throw Error('unexpected physical replay');
console.log(JSON.stringify({original_mask:65535,l1_radius:[2,31],physical_vertices:U.length,endpoint_tables:table.length,positive_integer_weights:total,physical_half_fits:table.length*U.length,
  ray_pair_controls:pairs,maximum_weighted_ordered_numerator:maximum,unordered_energy_bound:[maximum,2*total*62**2],gap_below_one_fiftieth:[3,384400],table},null,2));
