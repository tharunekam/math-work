'use strict';
function audit(){
'use strict';
const assert=(v,s)=>{if(!v)throw Error(s)};
const par=x=>{x^=x>>>16;x^=x>>>8;x^=x>>>4;return (0x6996>>>(x&15))&1};
const lines=[];
for(let a=1;a<8;a++)for(let b=a+1;b<8;b++)if(b<(a^b))lines.push([a,b,a^b]);
const es=lines.flatMap(([a,b,c])=>[[a,b],[a,c],[b,c]]);
const e=(a,b)=>a===0||b===0?0:1<<es.findIndex(([x,y])=>x===Math.min(a,b)&&y===Math.max(a,b));
const planes=[];
for(let i=0;i<7;i++){const [a,b]=lines[i];for(let z=0;z<8;z++){
 const P=[z,z^a,z^b,z^a^b].sort((x,y)=>x-y);if(z!==P[0])continue;
 planes.push({i,ms:P.map((_,k)=>{const [x,y,w]=P.filter((_,j)=>j!==k);return e(x,y)^e(x,w)^e(y,w)})});
}}
const reps=[0,1,8],counts=reps.map(()=>new Uint32Array(512)),marg=reps.map(()=>new Uint32Array(512*4*8));
for(let g=0;g<1<<21;g++){
 let z=0,o=0;for(const p of planes){let a=par(g&p.ms[0]);if(par(g&p.ms[1])===a&&par(g&p.ms[2])===a&&par(g&p.ms[3])===a){if(a)o|=1<<p.i;else z|=1<<p.i;}}
 for(let i=0;i<3;i++)if((z&reps[i])===z&&!(o&reps[i])){
  const k=g&511;counts[i][k]++;
  for(let j=0;j<4;j++)marg[i][k*32+j*8+((g>>(9+3*j))&7)]++;
 }
}
let min=[1,1],max=[0,1],minCase,maxCase,tests=0,full=0,minima=[];
for(let i=0;i<3;i++){
 let localMin=[1,1],localMax=[0,1];
 for(let k=0;k<512;k++)if(counts[i][k])for(let j=0;j<4;j++){
  let sum=0;for(let s=0;s<8;s++){
   const n=marg[i][k*32+j*8+s],d=counts[i][k];sum+=n;
   if(s===((reps[i]>>(j+3))&1?7:0)){assert(n===0,'forbidden');continue;}
   tests++;if(n)full++;
   if(n*min[1]<min[0]*d){min=[n,d];minCase=[i,k,j,s];}
   if(n*max[1]>max[0]*d){max=[n,d];maxCase=[i,k,j,s];}
   if(n*localMin[1]<localMin[0]*d)localMin=[n,d];
   if(n*localMax[1]>localMax[0]*d)localMax=[n,d];
  }
  assert(sum===counts[i][k],'marginal sum');
 }
 minima.push({localMin,localMax});
}
let bitMin=[1,1],bitCase,bitMinBy=[[],[],[]],bitChecks=0;
for(let i=0;i<3;i++){
 let bm=[1,1];
 for(let k=0;k<512;k++)if(counts[i][k])for(let j=0;j<4;j++)for(let b=0;b<3;b++)for(let val=0;val<2;val++){
  let n=0,d=counts[i][k];for(let s=0;s<8;s++)if(((s>>b)&1)===val)n+=marg[i][k*32+j*8+s];
  assert(32*n>=9*d,'uniform bit marginal');
  if(n*bitMin[1]<bitMin[0]*d){bitMin=[n,d];bitCase=[i,k,j,b,val]}
  if(n*bm[1]<bm[0]*d)bm=[n,d];bitChecks++;
 }
 bitMinBy[i]=bm;
}
assert(bitMin[0]*896===254*bitMin[1],'exact bit minimum');
// Independent inclusion-exclusion over forbidden affine-plane events.
let ieTests=0,ieMarginalChecks=0;
for(let i=0;i<3;i++){
 const t=reps[i],sums=new Int32Array(512),zero=new Int32Array(512*12);
 for(let S=0;S<1<<14;S++){
  const basis=new Int32Array(21),res=[];let rank=0,impossible=false;
  const reduce=(row)=>{for(let b=20;b>=9;b--)if((row&(1<<b))&&basis[b])row^=basis[b];return row;};
  for(let j=0;j<14&&!impossible;j++)if(S&(1<<j))for(let k=0;k<3;k++){
   const p=planes[j],row=reduce(p.ms[k]|(((t>>p.i)&1)<<21));
   const free=row&((1<<21)-512);
   if(free){basis[31-Math.clz32(free)]=row;rank++;}
   else if(row===1<<21){impossible=true;break;}
   else if(row)res.push(row);
  }
  if(impossible)continue;
  const weight=(par(S)?-1:1)*2**(12-rank),eq=Array.from({length:12},(_,b)=>reduce(1<<(9+b)));
  for(let key=0;key<512;key++)if(res.every(row=>par(row&key)===(row>>>21))){
   sums[key]+=weight;
   for(let b=0;b<12;b++){
    const row=eq[b];
    if(row&((1<<21)-512)){assert(rank<12,'free bit at full rank');zero[key*12+b]+=weight/2;}
    else if(par(row&key)===(row>>>21))zero[key*12+b]+=weight;
   }
   ieTests++;
  }
 }
 for(let k=0;k<512;k++){
  assert(sums[k]===counts[i][k],'IE conditional count');
  for(let b=0;b<12;b++){
   let n=0;for(let s=0;s<8;s++)if(!(s&(1<<(b%3))))n+=marg[i][k*32+Math.floor(b/3)*8+s];
   assert(n===zero[k*12+b],'IE bit marginal');ieMarginalChecks++;
  }
 }
}
// Explicit two-pencil geometry in F2^m for m=4..7, H=span(1,2).
let fibers=0,groups=0,transversals=0,crossChecks=0;
for(let m=4;m<=7;m++){
 const N=1<<m,B=[];for(let a=1;a<N;a++)for(let b=a+1;b<N;b++)if(b<(a^b))B.push([a,b,a^b]);
 const F=new Map();let low=0;
 for(const U of B){if(U.some(x=>x<4)){low++;continue;}
  const q=U.map(x=>x>>2).sort((a,b)=>a-b).join(',');if(!F.has(q))F.set(q,[]);F.get(q).push(U);}
 assert(low===3*(N/2-1)-2,'lower rank block count');assert(F.size===(B.length-low)/16,'fiber count');
 for(const blocks of F.values()){
  assert(blocks.length===16,'sixteen rank-two blocks');fibers++;
  const R=[1,2,3].map(l=>{const G=new Map();for(let i=0;i<16;i++){
   const U=blocks[i],key=[...U,l,...U.map(x=>x^l)].sort((a,b)=>a-b).join(',');
   if(!G.has(key))G.set(key,[]);G.get(key).push(i);}
   assert(G.size===4&&[...G.values()].every(g=>g.length===4),'four groups in parallel class');groups+=4;return [...G.values()];});
  for(let a=0;a<3;a++)for(let b=a+1;b<3;b++)for(const r of R[a])for(const c of R[b]){
   assert(r.filter(x=>c.includes(x)).length===1,'row-column transversal');transversals++;
  }
  for(let j=0;j<3;j++)for(const g of R[j]){
   const r=j+1,U=blocks[g[0]],W=[...U,r,...U.map(x=>x^r)],qv=[...new Set(U.map(x=>x>>2))];
   for(const omit of qv){
    const [a,b]=qv.filter(x=>x!==omit),A=W.filter(x=>x>>2===a),B=W.filter(x=>x>>2===b);
    assert(A.length===2&&B.length===2&&(A[0]^A[1])===r&&(B[0]^B[1])===r,'crossing plane');
    const ids=[];for(const x of A)for(const y of B)ids.push(blocks.findIndex(L=>L.includes(x)&&L.includes(y)));
    assert(new Set(ids).size===4&&ids.every(id=>g.includes(id)),'four different cross blocks');
    crossChecks++;
   }
  }
 }
}
let cornerMin=Infinity;
for(let b=0;b<16;b++){
 let x=1,y=1;for(let i=0;i<4;i++){const n=b&(1<<i)?9:23;x*=n;y*=32-n;}
 cornerMin=Math.min(cornerMin,x+y);
}
assert(cornerMin===85698,'sharp corner minimum');
let booleanChecks=0;
for(let n=0;n<128;n++){
 const [x,y,a,b,c,d,t]=Array.from({length:7},(_,i)=>(n>>i)&1);
 assert(((x^a^c)===t&&(x^b^d)===t&&(y^a^b)===t&&(y^c^d)===t)===
 (b===(a^y^t)&&c===(a^x^t)&&d===(a^x^y)),'two complementary forbidden patterns');
 booleanChecks++;
}
return {graphs:1<<21,min,max,minCase,maxCase,tests,full,minima,counts:counts.map(c=>c.reduce((a,b)=>a+b,0)),bitMin,bitCase,bitMinBy,bitChecks,ieTests,ieMarginalChecks,fibers,groups,transversals,crossChecks,booleanChecks,epsilonNumerator:cornerMin,epsilonDenominator:32**4};
}
console.log(JSON.stringify(audit()));
