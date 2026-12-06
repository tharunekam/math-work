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

function one(n,z,vl,vh){
 const N=BigInt(n),w=approximate(n),D=10000n,Q=1000000n,T=1000000n,dist=quadBudget(n,z),mu=[0,0,0,0,0,0,0,0];
 function down(a,b){return a<0n?-((-a+b-1n)/b):a/b;}
 function up(a,b){return -down(-a,b);}
 const codes=Array.from({length:8},()=>Array.from({length:n},()=>new Float64Array(n)));
 const wcoef=Array.from({length:n},(_,d)=>Array.from({length:n-d},(_,i)=>w[i]*w[i+d]));
 for(let d=1;d<n;d++)for(let k=Math.max(1,d-dist);k<=Math.min(n-1,d+dist);k++){const agg=Array(8).fill(0n);
 for(const a of wcoef[d]){
 const lo=D-up(D*a*BigInt(k*vh*vh)*c*c,U*U*1000000n*N*g*g),hi=D-down(D*a*BigInt(k*vl*vl)*g*g,U*U*1000000n*N*c*c);
 const abs=(a)=>a<0n?-a:a,top=abs(lo)>abs(hi)?abs(lo):abs(hi);
 agg[0]+=2n*up(T*hi**3n,D**3n);
 let pp=top,den=D;for(let j=2;j<=8;j++){pp*=top;den*=D;agg[j-1]+=2n*up(T*pp,den);}
 }for(let j=0;j<8;j++)codes[j][d][k]=safe(agg[j]);
 }
 const tot=[];for(let p=0;p<8;p++){let incumbent=null;
 function support(rate){const mat=codes[p].map((r,d)=>Float64Array.from(r,(v,k)=>!d||!k||Math.abs(d-k)>dist?-1e14:v-rate*(k-d)**2));
 const {psi,p:perm}=prices(mat);let en=0,sc=0n;
 for(let d=1;d<n;d++){let h=-Infinity;for(let k=Math.max(1,d-dist);k<=Math.min(n-1,d+dist);k++)h=Math.max(h,mat[d][k]-psi[k]);if(!Number.isSafeInteger(h)||!Number.isSafeInteger(psi[d]))throw Error("global prices");sc+=BigInt(h)+BigInt(psi[d]);en+=(d-perm[d])**2;}
 const bound=up((sc+N*T)*1000n+BigInt(rate)*N*N*BigInt(z),1000n*N*N);if(incumbent===null||bound<incumbent)incumbent=bound;return en;
 }let l=0,h=1;while(support(h)*1000>n*n*z){h*=2;if(h>2e11)throw Error("multiplier");}while(h-l>1){const mid=Math.floor((l+h)/2);if(support(mid)*1000>n*n*z)l=mid;else h=mid;}support(l);support(h);tot.push(Number(incumbent));}
 return {order:n,z,scales:[vl,vh],unit:Number(T),signedThird:tot[0],absolute:tot.slice(1)};
}
function verify(first,last,z,vl,vh){const rows=[];for(let n=first;n<=last;n++)rows.push(one(n,z,vl,vh));return {first,last,z,scales:[vl,vh],unit:1000000,signedThird:Math.max(...rows.map(r=>r.signedThird)),absolute:rows[0].absolute.map((_,k)=>Math.max(...rows.map(r=>r.absolute[k]))),rows};}
module.exports={verify};
