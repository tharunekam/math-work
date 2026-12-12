function replay(records){
 const ok=(b,s)=>{if(!b)throw Error(s)}, dot=(a,b)=>a[0]*b[0]+a[1]*b[1], gcd=(a,b)=>b===0n?(a<0n?-a:a):gcd(b,a%b);
 function one(B,ms,A,C,previous){
   const g=ms.length,q=BigInt((B+1)**2), mod=ms.map(BigInt),Q=mod.reduce((a,b)=>a*b,1n),weights=mod.map(m=>Q/m), all=[...A,...C], words=new Map, coords=new Map;
   for(const k of all){let v=BigInt(k),w=[];for(let i=g-1;i>=0;i--){let d=Number(v%q);v/=q;w[i]=[d%(B+1),Math.floor(d/(B+1))]}words.set(k,w);coords.set(k,[0,1].map(t=>w.reduce((sum,d,i)=>sum+BigInt(d[t])*weights[i],0n)))}
   ok(new Set([...coords.values()].map(String)).size===all.length,"disjoint");
   let relationTests=0;const cache=new Map;
   function isFree(s,i){
     const others=s.map((x,j)=>j).filter(j=>j!==i&&s[j]>0), coeff=others.map(j=>Number((weights[j]/mod[i])%mod[i])), limits=others.map(j=>Math.floor(2*Math.sqrt(s[i]*s[j]))),m=ms[i];
     function find(k,r,nz){if(k===others.length){relationTests++;return nz&&r%m===0}for(let c=-limits[k];c<=limits[k];c++)if(find(k+1,r+c*coeff[k],nz||c!==0))return true;return false}
     return !find(0,0,false);
   }
   function anchor(s){let k=s.join(",");if(cache.has(k))return cache.get(k);let i=s.findIndex((x,j)=>x>0&&isFree(s,j));cache.set(k,i);return i}
   const h=new Map, pins=new Map(all.map(a=>[a,new Map])), goodpins=new Map(all.map(a=>[a,new Map]));let G=0n,goodEdges=0,checks=0;
   for(const a of A)for(const b of C){
     const x=coords.get(a),y=coords.get(b),D=dot(x,x)+dot(y,y)-2n*dot(x,y),d=words.get(a).map((v,i)=>v.map((z,k)=>z-words.get(b)[i][k])),s=d.map(v=>dot(v,v)),i=anchor(s);
     for(let j=0;j<g;j++){ok((D-weights[j]**2n*BigInt(s[j]))%mod[j]===0n,"residue");checks++}
     const gram=d.flatMap((v,j)=>d.slice(j).map(w=>dot(v,w))).join(","),row=i<0?null:d.map(w=>dot(d[i],w)).join(",");
     if(!h.has(D))h.set(D,{count:0,gram:new Set,s:s.join(","),i,row});
     let o=h.get(D);ok(o.s===s.join(",")&&o.i===i,"norm word");if(i>=0){ok(row===o.row,"anchor row");goodEdges++;for(const p of [a,b])goodpins.get(p).set(D,(goodpins.get(p).get(D)||0)+1)}
     o.count++;o.gram.add(gram);G=gcd(G,D);
     for(const p of [a,b])pins.get(p).set(D,(pins.get(p).get(D)||0)+1);
   }
   let maxGood=0,maxGoodDegree=0;for(const p of all){let f=goodpins.get(p);maxGood=Math.max(maxGood,0,...f.values());maxGoodDegree=Math.max(maxGoodDegree,[...f.values()].reduce((a,b)=>a+b,0))}
   ok(maxGood<=4*(B+1),"general pin capacity");if(B===1)ok(maxGood<=4,"binary pin capacity");
   const fullAnchorFree=isFree(Array(g).fill(2*B*B),g-1);
   const result={K:h.size,primitive:G===1n,maxFiber:Math.max(...[...h.values()].map(o=>o.count)),multiGram:[...h.values()].filter(o=>o.gram.size>1).length,maxGram:Math.max(...[...h.values()].map(o=>o.gram.size)),minPin:Math.min(...[...pins.values()].map(x=>x.size)),maxPin:Math.max(...[...pins.values()].map(x=>x.size)),goodLabels:[...h.values()].filter(o=>o.i>=0).length,goodEdges,maxGoodDegree,maxGoodPinFiber:maxGood,signatures:cache.size,relationTests,checks,fullAnchorFree};
   if(previous)for(const key of ["K","primitive","maxFiber","multiGram","maxGram","minPin","maxPin"])ok(result[key]===previous[key],"replay "+key);
   return result;
 }
 return records.map(r=>{const near=r.B===2?[29,193,293]:r.m.length===3?[5,13,53]:[5,13,17,29,1277];return {B:r.B,n:r.n,m:r.m,c:r.c,near,before:one(r.B,r.m,r.initialA,r.initialB,r.before),after:one(r.B,r.m,r.A,r.Bmask,r.after),control:one(r.B,r.c,r.A,r.Bmask,r.control),shortRelationFree:one(r.B,near,r.A,r.Bmask,null)}});
}
const records = require('./results.json');
console.log(JSON.stringify(replay(records),null,2));
