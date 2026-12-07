"use strict";
function makePairRing(C,S){
 const D=S[0]*S[1],f=[0n,1n];
 for(let i=2;i<6*D+6;i++)f.push((f[i-2]+f[i-1])%C);
 const A=[];for(let a=0;a<D;a++)A.push(f[6*a+2],f[6*a+4]);
 return {D,A,f};
}
function gcdPair(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a;}
function sumDifferenceProduct(C,A,delta){
 let pr=1n;
 for(const a of A){
  const t=a+delta;let row=1n;
  for(let i=0;i<A.length;i++){
   row*=t-A[i];
   if((i&7)===7||i+1===A.length){pr=pr*(row%C)%C;row=1n;}
  }
 }
 return (pr+C)%C;
}
function canSeparate(C,A,delta){const keys=new Set(A);for(const a of A)if(keys.has((delta+a+C)%C))return false;return true;}
function screenPair(C,S,phase,left,right){
 const {D,A,f}=makePairRing(C,S);
 if(phase<0||phase>=6||left<0||left>=right||right>=D)throw Error("indices");
 const u=f[6*left+phase],v=f[6*right+phase],delta=((u*u-v*v)%C+C)%C;
 if(!canSeparate(C,A,delta))return {phase,left,right,identical_residue:true};
 const p=sumDifferenceProduct(C,A,delta),g=gcdPair(C,p);
 return {phase,left,right,identical_residue:false,ordered_pairs:A.length*A.length,
  residue:String(p),gcd:String(g)};
}
function evenOrdinaryTest(w,D,C) {
 const u=(5n*w*w+2n)%C;
 let a=2n,b=u;
 for(const bit of D.toString(2)){const c=(a*b-u)%C;if(bit==="0"){a=(a*a-2n)%C;b=c;}else{a=c;b=(b*b-2n)%C;}}
 return (a+1n+C)%C;
}
function separatingProduct(C,A,D,delta) {
 let p=1n;for(const a of A)p=p*evenOrdinaryTest(a+delta,D,C)%C;
 return p;
}
function auditOrdinaryTest(w,D,C){
 const u=(5n*w*w+2n)%C;let a=0n,b=1n;
 for(const bit of D.toString(2)){const t=a*a%C,v=(t*u+2n*a*b)%C,w=(b*b-t)%C;
  if(bit==="1"){a=(v*u+w)%C;b=-v;}else{a=v;b=w;}}
 return ((a*u+2n*b+1n)%C+C)%C;
}
function cliqueMax(vertices,edges){
 const adj=Array.from({length:vertices},()=>new Set());
 for(const [a,b] of edges){adj[a].add(b);adj[b].add(a);}
 let best=0;
 function go(rem,size){best=Math.max(best,size);while(rem.length&&size+rem.length>best){
  const u=rem.pop();go(rem.filter(v=>adj[u].has(v)),size+1);
 }}
 go(Array.from({length:vertices},(_,i)=>i),0);return best;
}
function checkPartition(C,S,phase,free,block,dual){
 const {A,D,f}=makePairRing(C,S),fixed=D/free,F=new Set(A);
 if(!Number.isInteger(fixed)||![0,1].includes(phase))throw Error("partition parameters");
 const tests=[],classCaps=[],factorSet=new Set();
 const zs=Array.from({length:D},(_,b)=>f[6*b+phase]**2n%C);
 const mod=x=>(x%C+C)%C;
 const evaluate=dual?auditOrdinaryTest:evenOrdinaryTest;
 const allOrdinary=dual?A.slice().reverse():A;
 if(A.some(v=>evaluate(v,D,C)!==0n))throw Error("ordinary equation");
 for(let c=0;c<fixed;c++){
  let cap=0;
  for(let first=0;first<free;first+=block){
   const bs=Array.from({length:Math.min(block,free-first)},(_,j)=>c+(first+j)*fixed),edge=[],cross=[];
   let batch=1n,accepted=0;
   for(let i=0;i<bs.length;i++)for(let j=i+1;j<bs.length;j++){
    const delta=mod(zs[bs[i]]-zs[bs[j]]);
    if(allOrdinary.some(v=>F.has((delta+v)%C))){edge.push([i,j]);continue;}
    let z=1n;for(const a of allOrdinary)z=z*evaluate(a+delta,D,C)%C;
    const g=gcdPair(z,C);if(g===1n){batch=batch*z%C;accepted++;}else{edge.push([i,j]);cross.push([i,j,String(g)]);if(g!==C)factorSet.add(String(g));}
   }
   if(gcdPair(C,batch)!==1n)throw Error("batch gcd");
   const mc=cliqueMax(bs.length,edge);cap+=mc;
   tests.push({c,first,size:bs.length,disjoint:accepted,possible_edges:edge,residual_gcds:cross,clique:mc,product:String(batch)});
  }
  classCaps.push(cap);
 }
 return {support:S,phase,free,block,classes:fixed,class_caps:classCaps,cap:Math.max(...classCaps),tests,new_factors:[...factorSet]};
}

module.exports={makePairRing,evenOrdinaryTest,auditOrdinaryTest,cliqueMax,checkPartition};
if(require.main===module){const fs=require("node:fs"),path=require("node:path"),read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8")),summary=read("composite-2139-source.json"),C=BigInt(summary.residual);for(const n of process.argv.slice(2)){const z=read(n);for(const dual of [false,true]){const r=checkPartition(C,z.support,z.phase,z.free,z.block,dual);const {methods,modulus,...expected}=z;if(modulus!==String(C)||JSON.stringify(r)!==JSON.stringify(expected))throw Error("replay mismatch "+n);}console.log(n,z.cap,z.new_factors);}}
