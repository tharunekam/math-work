"use strict";
function approximate(n){
 let a=new Float64Array(n).fill(2);
 for(let t=0;t<72;t++){
  let tot=0,w=0;for(let i=0;i<n;i++){tot+=a[i];w+=i*a[i];}
  const b=new Float64Array(n);let left=0;
  for(let i=0;i<n;i++){b[i]=Math.sqrt(n*n*a[i]/w);left+=a[i];w+=2*left-tot;}
  a=b;
 }
 return Array.from(a,(v,i)=>BigInt(Math.round(5e8*(v+a[n-1-i]))));
}




const unit=1000n,U=1000000000n,c=1000001n,g=1000000n,A=1024n;
function ceil(x,y){return (x+y-1n)/y;}
function safe(x){const y=Number(x);if(!Number.isSafeInteger(y))throw Error("integer magnitude");return y;}
function quadBudget(n,z){return Math.floor(Math.sqrt(z/1000)*n)+2;}
// Find exact assignment prices. The final upper bound is subsequently obtained directly
// from those prices, so the proof does not require the optimization routine.
function prices(cost){
 const N=cost.length-1,uc=new Float64Array(N+1),vc=new Float64Array(N+1),p=new Int32Array(N+1),way=new Int32Array(N+1);
 for(let i=1;i<=N;i++){
  p[0]=i;let col=0;const mv=new Float64Array(N+1).fill(Infinity),used=new Uint8Array(N+1);
  do{used[col]=1;const h=p[col],row=cost[h];let d=Infinity,b=0;
   for(let j=1;j<=N;j++)if(!used[j]){const t=-row[j]-uc[h]-vc[j];if(t<mv[j]){mv[j]=t;way[j]=col;}if(mv[j]<d){d=mv[j];b=j;}}
   for(let j=0;j<=N;j++)if(used[j]){uc[p[j]]+=d;vc[j]-=d;}else mv[j]-=d;col=b;
  }while(p[col]);
  do{const h=way[col];p[col]=p[h];col=h;}while(col);
 }
 return {psi:Array.from(vc,k=>-k),p};
}
function one(n,z,low,high){
 const w=approximate(n),G=Number(A),N=BigInt(n),lo=BigInt(low),hi=BigInt(high),dist=quadBudget(n,z),cache=new Map();
 if((BigInt(dist)*N)**2n*1000n < N**4n*BigInt(z))throw Error("grid distance");
 const inf=10000000000000;
 function vals(pair,k){
  const key=pair*n+k;if(cache.has(key))return cache.get(key);
  const K=BigInt(k),P=BigInt(pair),da=1000000n*A*N*c*c,db=1000000n*A*N*g*g;
  let x=da-P*K*lo*lo*g*g,y=db-(P+1n)*K*hi*hi*c*c;if(x<0n)x=-x;if(y<0n)y=-y;
  const upper=x*db>=y*da?[x,da]:[y,db],v=[];let pow=upper[0],den=upper[1];
  for(let j=2;j<=2;j++){pow*=upper[0];den*=upper[1];v[j]=safe(ceil(unit*pow,den));}
  cache.set(key,v);return v;
 }
 const result=Array(1).fill(0),sum=Array(1).fill(0);
 for(let i=0;2*i<n;i++){
  const sites=Array.from({length:n},()=>[]);for(let j=0;j<n;j++)if(i!==j)sites[Math.abs(i-j)].push(safe(A*w[i]*w[j]/(U*U)));
  const costs=Array.from({length:n},(_,d)=>Array.from({length:n},(_,k)=>{if(!d||!k||Math.abs(d-k)>dist)return null;return sites[d].map(b=>vals(b,k));}));
  for(let p=2;p<=2;p++){
   const row=costs.map((q,d)=>Float64Array.from(q,ar=>ar?ar.reduce((s,r)=>s+r[p],0):-inf));
   const T=100,N2=n*n,energy=n*n*z/1000;
   function support(lam){
    const cost=row.map((r,d)=>Float64Array.from(r,(v,k)=>T*v-lam*(k-d)**2));
    const {psi,p}=prices(cost);let score=0,consumed=0;
    for(let d=1;d<n;d++){let h=-Infinity;for(let k=Math.max(1,d-dist);k<=Math.min(n-1,d+dist);k++)h=Math.max(h,cost[d][k]-psi[k]);score+=h+psi[d];consumed+=(d-p[d])**2;}
    if(!Number.isSafeInteger(score)||psi.some(k=>!Number.isSafeInteger(k)))throw Error("assignment prices");
    return [safe(ceil((BigInt(score)+BigInt(T)*unit)*1000n+BigInt(lam*z*n*n),1000n*BigInt(T*n))),consumed];
   }
   let best=1e15;const centers=[0,0,18,72,180,512,1024,3072,8192],guess=Math.max(1,Math.round(centers[p]*100000/(n*n)));
   for(const ratio of [.25,.5,1,2,4,8]){const t=support(Math.max(1,Math.round(guess*ratio)));best=Math.min(best,t[0]);}
   result[p-2]=Math.max(result[p-2],best);sum[p-2]+=best*(2*i===n-1?1:2);
  }
 }
 return {order:n,z,scales:[low,high],upper:result,globalUpper:sum.map(x=>Math.ceil(x/n))};
}
function verify(a,b,z,l,h){const rows=[];for(let n=a;n<=b;n++)rows.push(one(n,z,l,h));return {order:[a,b],z,scales:[l,h],upper:rows[0].upper.map((_,j)=>Math.max(...rows.map(r=>r.upper[j]))),globalUpper:rows[0].globalUpper.map((_,j)=>Math.max(...rows.map(r=>r.globalUpper[j]))),rows};}
module.exports={verify};if(require.main===module)console.log(JSON.stringify(verify(...process.argv.slice(2).map(Number)),null,2));
