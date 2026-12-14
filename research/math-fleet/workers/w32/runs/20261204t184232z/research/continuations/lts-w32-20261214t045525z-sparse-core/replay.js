// node replay.js sparse-improved.json annular-results.json wedge-certificates.json
const fs=require('fs');
function replay(rows,old,cert){
 function norm(z){const u=BigInt(z[0])*2n-BigInt(z[1]),v=BigInt(z[1]);return (u*u+3n*v*v)/4n}
 function difference(a,b){return [a[0]-b[0],a[1]-b[1]]}
 function gcd(a,b){return b===0n?a:gcd(b,a%b)}
 const key=z=>z.join(",");
 let edgeCount=0, residueChecks=0, verified=[];
 for(const row of rows){
   let base=old[row.source_index], valid=new Set(base.coordinates.map(key)), union=[...row.A,...row.B];
   if(row.A.length!==row.n||row.B.length!==row.n||new Set(union.map(key)).size!==2*row.n||union.some(z=>!valid.has(key(z))||norm(z)<=1n))throw Error("mask invalid");
   const mod=x=>(x%base.P+base.P)%base.P;
   for(const r of [base.root,base.root2]){
     const R=new Set(union.map(([a,b])=>mod(a+b*r)));if(R.size!==union.length)throw Error("residue collision");residueChecks+=union.length;
   }
   let S=new Set(),count=0;for(let a of row.A)for(let b of row.B){S.add(norm(difference(a,b)).toString());count++}
   let palette=[...S].map(Number).sort((a,b)=>a-b),g=palette.reduce((a,b)=>gcd(a,BigInt(b)),0n);
   if(JSON.stringify(palette)!==JSON.stringify(row.palette)||g!==1n||palette.length!==row.K)throw Error("palette mismatch");
   edgeCount+=count;verified.push({P:row.P,n:row.n,K:palette.length,source_index:row.source_index,edges:count,minNorm:Number(union.map(norm).reduce((a,b)=>a<b?a:b))});
 }
 const W=old[cert.source_index].coordinates,N=W.length, pairs=[];
 for(let i=0;i<N;i++)for(let j=i+1;j<N;j++)pairs.push([i,j,Number(norm(difference(W[i],W[j])))]);
 let cache=new Map(),wedgeChecks=0,nonedgeChecks=0,uniqueBundles=0;
 for(const row of cert.cases){
   const k=row.T.join(",");
   if(!cache.has(k)){
      let labels=new Set(row.T),neighbors=Array.from({length:N},()=>new Set());
      for(let [i,j,l] of pairs)if(labels.has(l)){neighbors[i].add(j);neighbors[j].add(i)}
      let common=[];
      for(let [i,j,l] of pairs)if(!labels.has(l)){
        let c=0;for(let v of neighbors[i])if(neighbors[j].has(v))c++;common.push(c);nonedgeChecks++;
      }
      let degrees=neighbors.map(s=>s.size),cap=degrees.map(d=>Math.floor(d*d/4)).sort((a,b)=>b-a);
      common.sort((a,b)=>a-b);
      cache.set(k,{common,degrees,cap});uniqueBundles++;
   }
   let {common,degrees,cap}=cache.get(k),n=row.n,h=row.h;
   let low=common.slice(0,n*n).reduce((a,b)=>a+b,0),high=cap.slice(0,h).reduce((a,b)=>a+b,0);
   let highDegree=degrees.filter(x=>x>n+h-1).length;
   if(common.length!==row.nonedge_count||low!==row.lower||high!==row.upper||highDegree!==row.high_degree||common[0]!==row.min_common)throw Error("wedge certificate mismatch");
   wedgeChecks++;
 }
 return {cases:verified.length,edgeCount,residueChecks,verified,wedgeChecks,uniqueBundles,nonedgeChecks};
}
console.log(JSON.stringify(replay(...process.argv.slice(2).map(p=>JSON.parse(fs.readFileSync(p)))),null,2));
