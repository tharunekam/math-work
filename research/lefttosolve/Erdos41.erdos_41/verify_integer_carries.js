// Independent exact checks of integer carry and cross-scale window lemmas.
// Node.js, no packages. The asymptotic Fourier bounds are not tested here.
function run(){
const assert=(b,m)=>{if(!b)throw Error(m)};
function field(p){
 const M=p**3-1,mod=x=>((x%p)+p)%p;let c0,c1,c2,ok=false;
 outer:for(c2=0;c2<p;c2++)for(c1=0;c1<p;c1++)for(c0=1;c0<p;c0++){
  if(!Array.from({length:p},(_,x)=>x).some(x=>mod(x*x*x+c2*x*x+c1*x+c0)===0)){ok=true;break outer}
 }
 assert(ok,"irreducible cubic");
 const dec=a=>[a%p,Math.floor(a/p)%p,Math.floor(a/(p*p))],enc=a=>a[0]+p*a[1]+p*p*a[2];
 function mul(a,b){const A=dec(a),B=dec(b),C=[0,0,0,0,0];for(let i=0;i<3;i++)for(let j=0;j<3;j++)C[i+j]+=A[i]*B[j];for(let k=4;k>=3;k--){const t=mod(C[k]);C[k-3]-=t*c0;C[k-2]-=t*c1;C[k-1]-=t*c2}return enc(C.slice(0,3).map(mod))}
 function pow(a,n){let r=1;while(n){if(n%2)r=mul(r,a);a=mul(a,a);n=Math.floor(n/2)}return r}
 let n=M;const factors=[];for(let d=2;d*d<=n;d++)if(n%d===0){factors.push(d);while(n%d===0)n/=d}if(n>1)factors.push(n);
 let g=2;while(g<=M&&factors.some(d=>pow(g,M/d)===1))g++;assert(g<=M,"primitive");
 const log=new Int32Array(M+1).fill(-1);let x=1;for(let j=0;j<M;j++){assert(log[x]<0,"cycle");log[x]=j;x=mul(x,g)}assert(x===1,"cycle length");
 return {M,B:Array.from({length:p},(_,a)=>log[p+a])}
}
function counts(B,M){
 const triple=new Uint32Array(3*M),modTriple=new Uint32Array(M);
 for(const a of B)for(const b of B)for(const c of B){triple[a+b+c]++;modTriple[(a+b+c)%M]++}
 assert(modTriple.every(n=>n<=6),"modular triple multiplicity");
 const pair=[];for(let i=0;i<B.length;i++)for(let j=i;j<B.length;j++)pair.push({s:B[i]+B[j],w:i===j?1:2});
 assert(new Set(pair.map(p=>p.s%M)).size===pair.length,"modular pair injectivity");
 const R=new Uint32Array(M);
 for(const a of pair)for(const b of pair)R[(a.s-b.s+2*M)%M]++;
 for(let d=1;d<M;d++)assert(R[d]<=B.length,"nonzero fourth shift bound");
 const r=new Uint32Array(M);for(const p of pair)for(let x=0;x<M;x++)r[x]+=p.w*triple[x+p.s];
 return r;
}
let external=0,windowChecks=0,unimodalityChecks=0,clouds=0;const rows=[];
function bin4(n){return n*(n-1)*(n-2)*(n-3)/24}
for(let M=2;M<=80;M++){
 let a=[1];for(let i=0;i<5;i++){const b=Array(a.length+M-1).fill(0);for(let j=0;j<a.length;j++)for(let k=0;k<M;k++)b[j+k]+=a[j];a=b}
 for(let x=0;x<M;x++){assert(a[x+2*(M-1)]>=bin4(2*M+2)-5*bin4(M+2),"uniform main term");unimodalityChecks++}
 assert(a[2*(M-1)]===bin4(2*M+2)-5*bin4(M+2),"uniform endpoint formula");
}
for(const q of [3,5,7,11,13,17,19,23,29,31]){
 const {M,B}=field(q),S=B.slice(1),r=counts(B,M),s=counts(S,M),set=new Set(B);
 let exceptions=0;
 for(let x=0;x<M;x++)if(!set.has(x)){assert(r[x]>=s[x]&&r[x]-s[x]<=24*q,"deletion bound");if(10*r[x]<3*q*q)exceptions++;external++}
 for(const H of [1,Math.floor(M/100),Math.floor(M/64),Math.floor(M/32)])if(H>0){
  for(let x=2*H+1;x<=Math.floor(M/16);x++){
   let exact=0,cyclic=0,after=0,lossBound=0;
   const central=B.filter(b=>8*b>=3*M&&8*b<=5*M);
   for(const b of central)for(const d of B){
    const diff=d-b,mod=(diff+M)%M;
    if(Math.abs(diff-x)<=H){exact++;assert(4*d>=M&&4*d<=3*M,"central band");if(b!==B[0]&&d!==B[0])after++}
    if(Math.abs(mod-x)<=H)cyclic++;
   }
   for(const b of B)if(Math.abs(((b-B[0]+M)%M)-x)<=H)lossBound++;
   for(const b of B)if(Math.abs(((B[0]-b+M)%M)-x)<=H)lossBound++;
   assert(cyclic===exact,"integer no-wrap");assert(exact-after<=lossBound,"actual deletion window bound");windowChecks++;
  }
 }
 clouds++;rows.push({q,M,exceptions});
}
return {clouds,external,windowChecks,unimodalityChecks,rows};
}
console.log(JSON.stringify(run(),null,2));
