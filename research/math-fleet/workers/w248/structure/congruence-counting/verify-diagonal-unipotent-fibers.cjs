'use strict';
const fs=require('node:fs'), cp=require('node:child_process');
function literal(n,cap){
 const mod=x=>(x%n+n)%n,key=M=>{const v=M.map(mod),s=v.map(x=>mod(-x));return v.join(',')<s.join(',')?v.join(','):s.join(',');};
 const I=[1,0,0,1],D=new Map([[key(I),0]]);let q=[I];
 for(let r=1;r<=cap;r++){const next=[];for(const [a,b,c,d] of q)for(const M of [[b,-a,d,-c],[a,a+b,c,c+d],[a,b-a,c,d-c]]){
  const k=key(M);if(!D.has(k)){D.set(k,r);next.push(M.map(mod));}
 }q=next;}return {distance:m=>D.get(key(m))??null,size:D.size};
}
function verify(binary){const reports=[];
 for(const [n,cap] of [[5,6],[8,7],[9,8],[12,9],[15,8],[16,11],[17,12],[21,8],[22,13],[25,10],[26,13],[27,13]]){
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  const units=[];for(let u=1;2*u<=n;u++)if(gcd(u,n)===1)units.push(u);
  const out=cp.execFileSync(binary,[n,cap,1,...units].map(String),{encoding:'utf8'}).trim().split('\n').map(JSON.parse),graph=literal(n,cap);
  let pairs=0,missing=0;
  for(let i=0;i<units.length;i++){const z=out[i],u=units[i];let v=1;while(v*u%n!==1)v++;
   if(z.n!==n||z.unit!==u||z.cap!==cap||z.distances.length!==n)throw Error('row labels');const hist=Array(cap+2).fill(0);
   for(let e=0;e<n;e++){const d=graph.distance([u,u*e,0,v]);if(d!==z.distances[e])throw Error('bad distance '+[n,u,e,d,z.distances[e]]);
    hist[d??cap+1]++;if(d===null)missing++;pairs++;}
   if(hist.join()!==z.histogram.join())throw Error('histogram');
  }reports.push({n,cap,units:units.length,groupBall:graph.size,tested:pairs,beyond:missing});
 }return reports;
}
if(require.main===module)console.log(JSON.stringify(verify(process.argv[2]||'./diagonal-unipotent-fibers')));module.exports={verify};
