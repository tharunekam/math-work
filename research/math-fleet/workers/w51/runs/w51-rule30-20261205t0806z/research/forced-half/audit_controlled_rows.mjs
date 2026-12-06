// Exact forward branching under both possible boundary bits. Run with node.
const tick=(b,x)=>(x>>1n)^(x|((x<<1n)+BigInt(b)));
const report=[];
let capacities=[1,1], arity=0, successorPairs=0;
for(let x=0n;x<2n**16n;x++){
 const f=tick(0,x), t=tick(1,x);
 if((x&1n)===1n ? f!==t : (f^t)!==1n)throw Error("boundary split "+x);
 successorPairs++;
}
for(const v of [0n,1n,2n,3n,15n,341n]){
 let rows=new Set([v]), weights=new Map([[v,1]]), layers=[];
 capacities=[1,1];
 for(let n=0;n<=40;n++){
  let white=0,total=0;
  for(const [x,w] of weights){white+=Number((x&1n)===0n);total+=w}
  if(white>rows.size || rows.size!==weights.size || total>capacities[Number(v&1n)])throw Error("bound");
  layers.push({t:n,reachable:rows.size,white,cover:total,capacity:capacities[Number(v&1n)]});
  if(n===40)break;
  const next=new Map();
  const append=(x,w)=>next.set(x,(next.get(x)||0)+w);
  for(const [x,w] of weights){append(tick(0,x),w);if(!(x&1n))append(tick(1,x),w)}
  const distinct=new Set();
  for(const x of rows){distinct.add(tick(0,x));distinct.add(tick(1,x));arity+=2}
  for(const x of next.keys())if(!distinct.has(x))throw Error("coverage "+x);
  weights=next;rows=distinct;capacities=[capacities[0]+capacities[1],capacities[0]];
 }
 report.push({x:v.toString(),layers});
}
console.log(JSON.stringify({method:"big integer physical updates; independently de-duplicated sets and weighted tree",successorPairs,arity,report},null,2));
