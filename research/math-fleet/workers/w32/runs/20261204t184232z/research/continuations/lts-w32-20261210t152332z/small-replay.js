function replay(small,stars){
 const assert=(v,s)=>{if(!v)throw Error(s)},N=([x,y])=>x*x+y*y;
 function product([x,y],[u,v]){return [(x+y)*(u+v)-x*v-y*u-2n*y*v,x*v+y*u]}
 function power([x,y],k){let a=0n,b=0n,c=1n;for(let j=0;j<=k;j++){const v=c*x**BigInt(k-j)*y**BigInt(j);if(j%2===0)a+=j%4===0?v:-v;else b+=j%4===1?v:-v;if(j<k)c=c*BigInt(k-j)/BigInt(j+1)}return [a,b]}
 function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
 let pairs=0,checks=0,unitChecks=0,witnessChecks=0,starEdges=0,smallRows=0,smallCollisionRows=0;
 for(const [kind,data] of [["small",small],["stars",stars]])for(const c of data){
  const A=c.A.map(a=>a.map(BigInt)),ds=(kind==="small"?c.ds:[["2","1"]]).map(a=>a.map(BigInt)),levels=kind==="small"?c.levels:[1],ps=ds.map(N),M=levels.reduce((a,v)=>a*(v+1),1),words=Array.from({length:M},(_,i)=>{const w=[];for(let k=levels.length-1;k>=0;k--){w.unshift(i%(levels[k]+1));i=Math.floor(i/(levels[k]+1))}return w});
  for(const a of A)for(const p of ps){assert(N(a)%p!==0n,"base unit");unitChecks++}
  const C=words.map(w=>A.map(a=>w.reduce((z,k,j)=>product(product(z,power(ds[j],k)),power([ds[j][0],-ds[j][1]],levels[j]-k)),a))),keys=new Set(C.flat().map(a=>a.join(",")));assert(keys.size===c.n&&C.flat().every(a=>!keys.has(a.map(z=>-z).join(","))),"disjoint");
  let G=0n,commonEdges=0,maxFiber=0,maxFullFiber=0,localCollision=0;const all=new Set(),buckets=new Map();
  for(let i=0;i<M;i++)for(let a=0;a<A.length;a++){
   const fullRow=new Map(),[x,y]=C[i][a];
   for(let j=0;j<M;j++){
    const d=words[i].map((v,k)=>Math.abs(v-words[j][k])),key=d.join(","),B=buckets.get(key)||new Set();buckets.set(key,B);
    const row=new Map();for(const [u,v] of C[j]){const L=N([x,y])+N([u,v])+2n*(x*u+y*v);assert(L>0n,"positive");pairs++;all.add(L);B.add(L);G=gcd(G,L);row.set(L,(row.get(L)||0)+1);fullRow.set(L,(fullRow.get(L)||0)+1);
      for(let k=0;k<ps.length;k++){const q=ps[k]**BigInt(levels[k]-d[k]);assert(L%q===0n&&(!d[k]||L%(q*ps[k])!==0n),"gap valuation");checks++}
      if(kind==="stars"&&L===BigInt(c.L))commonEdges++;
    }
    if(i!==j){const f=Math.max(...row.values());maxFiber=Math.max(maxFiber,f);if(kind==="small"){smallRows++;if(f>1){smallCollisionRows++;localCollision++}}}
   }maxFullFiber=Math.max(maxFullFiber,...fullRow.values());
  }
  assert(all.size===c.K&&G===1n,"palette gcd");
  if(kind==="small"){assert(maxFiber===c.maxFiber&&localCollision===c.collisionRows,"small fiber");for(const g of c.gapStats)assert(buckets.get(g.gap).size===g.K,"actual gap labels")}
  else{assert(maxFullFiber===c.maxFiber&&commonEdges===c.commonEdges&&buckets.get("0").size===c.Kwithin&&buckets.get("1").size===c.Kcross,"star summary");
  const [x,y]=C[1][2];for(const [u,v] of C[0].slice(3)){assert(N([x,y])+N([u,v])+2n*(x*u+y*v)===BigInt(c.L),"star pinned witness");witnessChecks++}starEdges+=commonEdges;}
 }
 return {smallCases:small.length,starCases:stars.length,pairs,checks,unitChecks,witnessChecks,starEdges,smallRows,smallCollisionRows}
}
const fs=require('node:fs');
console.log(JSON.stringify(replay(JSON.parse(fs.readFileSync('small-prime.json','utf8')),JSON.parse(fs.readFileSync('small-buffer-stars.json','utf8'))),null,2));
