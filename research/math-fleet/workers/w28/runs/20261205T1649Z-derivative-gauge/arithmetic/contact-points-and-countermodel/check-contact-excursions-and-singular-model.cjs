'use strict';
// Exact discrete replay, counting only grid cells wholly inside each excursion.
function ck(v,w){if(!v)throw Error(w);}
function fac(n){let a=1n;for(let j=2;j<=n;j++)a*=BigInt(j);return a;}
function row(n){return Array.from({length:2**n},(_,m)=>{
  let w=1n,ones=1n,cnt=0;for(let j=1;j<=n;j++){
    if((m>>(n-j))&1){ones*=BigInt(j);cnt++;}else w*=BigInt(j);
  }ck(w*ones===fac(n),'word formula');return {w,cnt,m};
});}
let cylinders=0,heavy=0,maxOnes=0,checksum=0n;
for(let n=2;n<=16;n++){
  const a=row(n),total=fac(n+1),mesh=BigInt(2**n);ck(a.reduce((s,v)=>s+v.w,0n)===total,'normalization');
  for(const v of a){cylinders++;if(v.w*mesh>=total){heavy++;maxOnes=Math.max(maxOnes,v.cnt);checksum=(checksum*65537n+BigInt(v.m))%((1n<<107n)-1n);}}
}
const n=6,w=2**n,blocks=24,a=row(n),dw=fac(n+1),den=BigInt(blocks)*dw,N=blocks*w,gate=BigInt(N);
const F=[0n];for(let k=0;k<blocks;k++)for(const v of a)F.push(F.at(-1)+v.w);
ck(F.length===N+1&&F.at(-1)===den,'pasting');const G=F.map((v,i)=>2n*gate*v-BigInt(i)*den),M=G.slice();
for(let i=N-1;i>=0;i--)if(M[i+1]<M[i])M[i]=M[i+1];
let excursionCount=0,goodCount=0,uniformRight=0,uniformLeft=0,centralLength=0,largest=0;
for(let i=1;i<N;i++){
  if(G[i]<=M[i])continue;const start=i;while(i<N&&G[i]>M[i])i++;const b=i;
  ck(G[start-1]===M[start-1]&&G[b]===M[b]&&G[start-1]<=G[b],'boundary interpolation');
  for(let t=start;t<b;t++)ck(G[t]>G[b]&&M[t]===G[b],'open component');
  excursionCount++;largest=Math.max(largest,b-start);
  for(let t=b;t<=N;t++){ck(2n*gate*(F[t]-F[b])>=BigInt(t-b)*den,'right cone');uniformRight++;}
  let good=true;for(let t=0;t<b;t++){
    if(t>=start)ck(2n*gate*(F[b]-F[t])<=BigInt(b-t)*den,'own left cone');
    if(gate*(F[b]-F[t])>4n*BigInt(b-t)*den)good=false;uniformLeft++;
  }
  if(good){goodCount++;centralLength+=Math.max(0,Math.min(b,18*w)-Math.max(start,6*w));}
}
ck(goodCount>10&&centralLength>3*w,'coverage');
console.log(JSON.stringify({digitCylinders:cylinders,heavy,maxOnes,checksum:String(checksum),pastedCells:N,
 excursionCount,goodCount,uniformRight,uniformLeft,centralLength,largest},null,2));
