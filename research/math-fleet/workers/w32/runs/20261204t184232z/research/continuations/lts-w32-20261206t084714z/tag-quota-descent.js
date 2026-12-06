const fs=require('fs');
const experiment=function experiment(data){
 const sq=z=>z[0]*z[0]+z[1]*z[1], key=z=>z.join(","), dist=(a,b)=>sq([a[0]-b[0],a[1]-b[1]]), mod=(x,p)=>(x%p+p)%p;
 const tag=(z,s)=>s.slots.filter((_,j)=>j%2===0).map(({p,s:root},i)=>s.best.values[2*i].indexOf(mod(z[0]+root*z[1],p))).join("");
 function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
 let seed=314159265; const random=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};
 return data.map(s=>{
  const H=Math.ceil(1.5*s.best.height),L=Math.ceil(2*Math.sqrt(H/s.P))+3;
  const pools=[s.best.A,s.best.B].map(points=>{
   let reps=new Map;for(let z of points)reps.set(tag(z,s),z);
   let pool=new Map;
   for(let [t,z] of reps)for(let a=-L;a<=L;a++)for(let b=-L;b<=L;b++){let v=[z[0]+s.g[0]*a-s.g[1]*b,z[1]+s.g[1]*a+s.g[0]*b];if(sq(v)<=H)pool.set(key(v),{z:v,t})}
   return [...pool.values()].sort((a,b)=>a.z[0]-b.z[0]||a.z[1]-b.z[1])
  });
  const optim=(flexible)=>{
   let colors=[s.best.A.map(z=>z.slice()),s.best.B.map(z=>z.slice())], hist=new Map, occupied=colors.map(C=>new Set(C.map(key))), quotas=colors.map(C=>{let m=new Map;for(let z of C){let t=tag(z,s);m.set(t,(m.get(t)||0)+1)}return m});
   let change=(v,delta)=>{let m=(hist.get(v)||0)+delta;if(m<0)throw Error("negative");if(m===0)hist.delete(v);else hist.set(v,m)};
   for(let a of colors[0])for(let b of colors[1])change(dist(a,b),1);
   const initial=hist.size;let accepted=0,attempted=0,strict=0;
   for(let i=0;i<12000;i++){
    let c=random()>>>31,idx=(random()>>>8)%s.n,old=colors[c][idx],oldTag=tag(old,s),v=pools[c][(random()>>>8)%pools[c].length];
    if(occupied[c].has(key(v.z))||(!flexible&&v.t!==oldTag)||(v.t!==oldTag&&quotas[c].get(oldTag)===1))continue;
    attempted++;let before=hist.size;
    for(let z of colors[1-c]){change(dist(old,z),-1);change(dist(v.z,z),1)}
    if(hist.size<before||(hist.size===before&&sq(v.z)<sq(old))){
     if(hist.size<before)strict++;accepted++;occupied[c].delete(key(old));occupied[c].add(key(v.z));colors[c][idx]=v.z;
     if(v.t!==oldTag){quotas[c].set(oldTag,quotas[c].get(oldTag)-1);quotas[c].set(v.t,quotas[c].get(v.t)+1)}
    }else for(let z of colors[1-c]){change(dist(v.z,z),-1);change(dist(old,z),1)}
   }
   let palette=[...hist].sort((a,b)=>a[0]-b[0]),divisor=palette.reduce((a,[d])=>gcd(a,d),0);
   return {flexible,initial,attempted,accepted,strict,A:colors[0],B:colors[1],palette,divisor,quotas:quotas.map(q=>[...q].sort()),height:Math.max(...colors.flat().map(sq))}
  };
  return {blocks:s.blocks,n:s.n,P:s.P,g:s.g,slots:s.slots,values:s.best.values,heightLimit:H,poolCounts:pools.map(x=>x.length),fixed:optim(false),flexible:optim(true)}
 })
};
const review=function review(rows){
 let pairCount=0,entries=0,slotChecks=0,primitive=0,improved=0,variableBetter=0;let summaries=[];
 for(let row of rows){
  let sr={blocks:row.blocks,n:row.n};
  for(let name of ["fixed","flexible"]){
   let q=row[name],sets=[q.A,q.B],m=new Map,counts=[new Map,new Map],G=0n;
   if(q.A.length!==row.n||q.B.length!==row.n||new Set([...q.A,...q.B].map(z=>z.toString())).size!==2*row.n)throw Error("sizes");
   for(let c=0;c<2;c++)for(let [x,y] of sets[c]){
    if(BigInt(x)**2n+BigInt(y)**2n>BigInt(row.heightLimit))throw Error("height");
    let bits=row.slots.map(({p,s},j)=>{let z=BigInt(x)+BigInt(s)*BigInt(y),m=BigInt(p),v=Number((z%m+m)%m);slotChecks++;return row.values[j].indexOf(v)});
    if(bits.some(b=>b<0))throw Error("invalid slot");
    let tag="";for(let j=0;j<bits.length;j+=2){if((bits[j]^bits[j+1])!==c)throw Error("color");tag+=bits[j]}
    counts[c].set(tag,(counts[c].get(tag)||0)+1)
   }
   if(JSON.stringify(counts.map(q=>[...q].sort()))!==JSON.stringify(q.quotas))throw Error("quota");
   if(counts.some(q=>q.size!==2**row.blocks.length))throw Error("tag loss");
   for(let a of q.A)for(let b of q.B){
    let dx=BigInt(a[0])-BigInt(b[0]),dy=BigInt(a[1])-BigInt(b[1]),d=dx*dx+dy*dy;
    if(d<=0n||row.blocks.some(bl=>bl.every(p=>d%BigInt(p)!==0n)))throw Error("uncovered");
    let k=Number(d);if(BigInt(k)!==d)throw Error("overflow");
    m.set(k,(m.get(k)||0)+1);pairCount++;
   }
   let pal=[...m].sort((a,b)=>a[0]-b[0]);if(JSON.stringify(pal)!==JSON.stringify(q.palette))throw Error("palette");
   for(let [x] of pal){let d=BigInt(x);while(d){[G,d]=[d,G%d]}}
   if(Number(G)!==q.divisor)throw Error("gcd");
   primitive+=Number(G===1n);improved+=Number(pal.length<q.initial);entries+=pal.length;
   sr[name]={initial:q.initial,palette:pal.length,gcd:Number(G),minQuota:Math.min(...q.quotas.flat().map(x=>x[1])),maxQuota:Math.max(...q.quotas.flat().map(x=>x[1])),accepted:q.accepted,attempted:q.attempted,height:q.height}
  }
  variableBetter+=Number(sr.flexible.palette<sr.fixed.palette);summaries.push(sr)
 }
 return {scopes:rows.length,pairCount,entries,slotChecks,primitive,improved,variableBetter,summaries}
};
const results=experiment(JSON.parse(fs.readFileSync(process.argv[2],'utf8')).results);console.log(JSON.stringify({results,audit:review(results)},null,2));
