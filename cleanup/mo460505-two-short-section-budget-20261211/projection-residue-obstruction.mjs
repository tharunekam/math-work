// Exact finite regression for the residue and affine parity deductions.
import assert from 'node:assert/strict';
const points = d => {
  const out = [];
  for(let i=1;i<3**d;i++){
    let x=i, v=[];
    for(let j=0;j<d;j++){v.push(x%3);x=Math.floor(x/3);}
    if(v.find(x=>x!==0)===1)out.push(v);
  }
  return out;
};
const orth=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0)%3===0;
const planes=(d)=>points(d).map(n=>points(d).map((v,i)=>orth(n,v)?i:-1).filter(i=>i>=0));
const lines2=planes(3);
let maxUnion=0, triples=0;
for(let a=0;a<13;a++)for(let b=a+1;b<13;b++)for(let c=b+1;c<13;c++){
  triples++; maxUnion=Math.max(maxUnion,new Set([...lines2[a],...lines2[b],...lines2[c]]).size);
}
assert.equal(maxUnion,10);
const h=planes(4), lineMap=new Map();
for(let i=0;i<h.length;i++)for(let j=i+1;j<h.length;j++){
  const intersection=h[i].filter(x=>h[j].includes(x));
  assert.equal(intersection.length,4);
  const key=intersection.join(',');
  lineMap.set(key,(lineMap.get(key)||0)+1);
}
assert.equal(h.length,40); assert.equal(lineMap.size,130);
assert([...lineMap.values()].every(x=>x===6)); // choose(4,2)
let candidates=[];
for(let a=0;a<=45;a++)for(let b=0;b<=22;b++){
  let rem=45-a-2*b;
  if(rem<0||rem%3!==0)continue;
  let t=rem/3;
  if(a+b>0&&a+b<=4)continue;
  if(a+b===5)continue;
  if(a+b===6&&(a===0||b===0))continue;
  candidates.push({a,b,t,D:b+3*t});
}
assert.deepEqual(candidates.filter(x=>x.a+x.b===6),[{a:3,b:3,t:12,D:39}]);
const sliceCases=[];
for(let x=0;x<=1;x++)for(let y=0;y<=1;y++)for(let z=0;z<=1;z++){
 const n=x+y+z;
 if([x,y,z].every(v=>(3*(12-n)+9*v)%2===0))sliceCases.push([n,x,y,z]);
}
assert.deepEqual(sliceCases,[[0,0,0,0],[3,1,1,1]]);
let fibreCases=0,minTriples=7;
for(let a=0;a<3**6;a++){
  let x=a, v=[];
  for(let j=0;j<6;j++){v.push([0,2,3][x%3]);x=Math.floor(x/3);}
  if(v.reduce((s,y)=>s+y,0)!==15)continue;
  fibreCases++;minTriples=Math.min(minTriples,v.filter(y=>y===3).length);
}
assert.equal(minTriples,3);
const intersectingPairs=48, maximum=66-54;
assert(intersectingPairs>maximum);
console.log(JSON.stringify({projectivePlaneLineTriples:triples,maxUnion,solidPlanes:h.length,solidLines:lineMap.size,planesPerLine:4,sixClass:candidates.filter(x=>x.a+x.b===6),sliceCases,fibreCases,minTriples,intersectingPairs,maximum},null,2));
