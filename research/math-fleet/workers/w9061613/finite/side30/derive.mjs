import {readFileSync} from 'node:fs';
function normalize(r){const n=r.n,a=Math.floor(n/2)-1,b=n-2-a,widths=[a,a,b,b],K=r.chosen,limit=Math.max(...K.data.map(d=>d.max))+1,nodes=[],intern=new Map();
  function reduce(list,order,fallback,k){if(!list.length)return fallback;if(k===order.length){if(list.length!==1)throw Error('duplicate mask');return list[0][1]} const field=order[k],left=[],right=[];for(const row of list)(Math.floor(row[0]/2**field)%2?right:left).push(row);let lo=reduce(left,order,fallback,k+1),hi=reduce(right,order,fallback,k+1);if(lo===hi)return lo;let key=[field,lo,hi].join();if(!intern.has(key)){intern.set(key,limit+nodes.length);nodes.push([field,lo,hi])}return intern.get(key);}
  const roots=K.data.map((z,i)=>reduce(z.values,Array.from({length:2*widths[i]},(_,j)=>Math.floor(j/2)+widths[i]*(j%2)),z.fallback,0));
  function score(side,m){let q=roots[side];for(let k=0;q>=limit;k++){if(k>=2*widths[side])throw Error('BDD depth');let [p,l,h]=nodes[q-limit];q=Math.floor(m/2**p)%2?h:l;}return q;}
  for(let s=0;s<4;s++){let z=K.data[s],map=new Map(z.values);for(let [m,p] of z.values)if(score(s,m)!==p)throw Error('wrong known');for(let j=0;j<15000;j++){let m=Math.floor((4**widths[s])*((0.6180339887498949*j)%1));if(score(s,m)!==(map.get(m)??z.fallback))throw Error('bad unknown')}}
  return {n,widths,terminals:limit,scale:K.scale,target:K.target,rounds:K.rounds,roots,nodes,rows:r.catalogs,exceptions:K.data.map(z=>z.values.length)}}
const p=JSON.parse(readFileSync(new URL('./potential.json',import.meta.url),'utf8'));
const d={fallback:p.lower,max:p.max,values:p.values};
console.log(JSON.stringify(normalize({n:p.n,chosen:{scale:p.scale,target:p.target,rounds:p.rounds.length,data:Array(4).fill(d)},catalogs:p.rounds[0].rows})));

