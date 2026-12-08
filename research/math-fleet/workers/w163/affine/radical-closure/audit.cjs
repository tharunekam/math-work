"use strict";
function audit(){
const assert=(p,m)=>{if(!p)throw Error(m)};
const parity=x=>{let p=0;while(x){x&=x-1n;p^=1}return p};
const C2=n=>n*(n-1)/2;
let seed=90251731;const rnd=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};
let counts={forms:0,pointTests:0,radicalTests:0,mixedRows:0,cubeIdentities:0,cubeCompletions:0,exactMarginals:0,exactPairs:0,rankMonotonicity:0};
for(let r=2;r<=5;r++){
const N=1<<r,E=[],idx=Array.from({length:r},()=>Array(r).fill(-1));
for(let i=0;i<r;i++)for(let j=i+1;j<r;j++){idx[i][j]=idx[j][i]=E.length;E.push([i,j])}
const M=E.length, pairs=[],pi=Array.from({length:M},()=>Array(M).fill(-1));
for(let i=0;i<M;i++)for(let j=i+1;j<M;j++){pi[i][j]=pi[j][i]=pairs.length;pairs.push([i,j])}
const bit=i=>1n<<BigInt(i), wb=(i,j)=>i===j?0n:bit(pi[i][j]);
const wedge=(x,y)=>{let z=0;for(let i=0;i<M;i++){let [a,b]=E[i];if((((x>>a)&1)*((y>>b)&1))^(((x>>b)&1)*((y>>a)&1)))z|=1<<i}return z};
const wedge2=(x,y)=>{let z=0n;for(let i=0;i<M;i++)for(let j=i+1;j<M;j++)if((((x>>i)&1)*((y>>j)&1))^(((x>>j)&1)*((y>>i)&1)))z|=wb(i,j);return z};
const T=(x,y,z)=>{let a=wedge(x,y),b=wedge(x,z),c=wedge(y,z);return wedge2(a,b)^wedge2(a,c)^wedge2(b,c)};
const p=x=>{let z=0;for(let i=0;i<M;i++){let [a,b]=E[i];if(((x>>a)&1)&&((x>>b)&1))z|=1<<i}return z};
const F=Array.from({length:M},(_,i)=>Array.from({length:M},(_,j)=>{
 if(i===j)return 0n;
 let [a,b]=E[i],[c,d]=E[j];
 if(new Set([a,b,c,d]).size<4)return wb(i,j);
 return wb(idx[a][c],idx[b][d])^wb(idx[a][d],idx[b][c]);
}));
const constraints=[],dropped=new Set();
for(let i=0;i<r;i++)for(let j=i+1;j<r;j++)for(let k=j+1;k<r;k++){
 let t=T(1<<i,1<<j,1<<k),q=pi[idx[i][j]][idx[i][k]];
 constraints.push([t,q]);dropped.add(q)
}
const free=pairs.map((_,i)=>i).filter(i=>!dropped.has(i));
const extras=Array.from({length:N},(_,i)=>i).filter(x=>p(x)!==0);
const rows=Array.from({length:N},(_,x)=>E.map(([i,j])=>T(1<<i,1<<j,x)));
const triples=[];
for(let x=1;x<N;x++)for(let y=x+1;y<N;y++)for(let z=y+1;z<N;z++)triples.push([x,y,z,T(x,y,z)]);
const marginal=Array(N).fill(0),joint=Array.from({length:N},()=>Array(N).fill(0));
const iterations=r<=4?2**free.length:400;
for(let s=0;s<iterations;s++){
 let b=0n;for(let k=0;k<free.length;k++)if(r<=4?((s>>k)&1):((rnd()>>>23)&1))b|=bit(free[k]);
 for(const [t,q] of constraints)if(parity(b&t))b^=bit(q);
 for(const [t] of constraints)assert(!parity(b&t),"basis parity");
 const A=F.map(row=>row.reduce((mask,t,i)=>mask|(parity(b&t)<<i),0));
 const good=Array(N).fill(false);
 for(let x=0;x<N;x++){
   const d=rows[x].map(t=>parity(b&t));
   for(let i=0;i<M;i++){assert(d[i]===parity(BigInt(A[i]&p(x))),"radical equation");counts.radicalTests++}
   good[x]=d.every(v=>!v);counts.pointTests++;
   if(good[x])marginal[x]++;
 }
 for(const [x,y,z,t] of triples)if(good[x]&&good[y]&&good[z]){assert(!parity(b&t),"mixed closure");counts.mixedRows++}
 for(let i=0;i<extras.length;i++)for(let j=i+1;j<extras.length;j++)if(good[extras[i]]&&good[extras[j]])joint[extras[i]][extras[j]]++;
 for(let z=0;z<20;z++){
  let a=rnd()%N,u=rnd()%N,v=rnd()%N,w=rnd()%N;
  let pts=[a,a^u,a^v,a^w,a^u^v,a^u^w,a^v^w,a^u^v^w];
  if(new Set(pts).size===8 && pts.slice(0,7).every(x=>good[x])){assert(good[pts[7]],"cube completion");counts.cubeCompletions++}
 }
 counts.forms++;
}
if(r<=4)for(let i=0;i<extras.length;i++){
 let x=extras[i];assert(marginal[x]===iterations/2**(M-1),"one extra marginal");counts.exactMarginals++;
 for(let j=i+1;j<extras.length;j++){
  let y=extras[j],pop=x=>parity(0n)+x.toString(2).replace(/0/g,"").length;
  let exc=[2,3].includes(pop(x))&&[2,3].includes(pop(y))&&[1,2].includes(pop(x^y));
  assert(joint[x][y]===iterations/2**(2*M-3-(exc?1:0)),"two extra marginal");counts.exactPairs++;
 }
}
for(let a=0;a<N;a++)for(let z=0;z<200;z++){
 let u=rnd()%N,v=rnd()%N,w=rnd()%N, q=0;
 for(let t=0;t<8;t++)q^=p(a^((t&1)?u:0)^((t&2)?v:0)^((t&4)?w:0));
 assert(!q,"quadratic cube");counts.cubeIdentities++;
}
}
for(let r=1;r<=100;r++){let M=C2(r),d=h=>h*M-C2(h+1);for(let h=0;h<M;h++){assert(d(h+1)-d(h)===M-h-1,"d monotone");counts.rankMonotonicity++}}
return counts
}
console.log(JSON.stringify(audit()));
