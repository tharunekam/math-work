"use strict";
const UNIT=1000000n;
function root(num,den,up){
 let v=BigInt(Math.floor(Math.sqrt(Number(num)/Number(den))));
 while((v+1n)**2n*den<=num)v++;
 while(v*v*den>num)v--;
 return up&&v*v*den<num?v+1n:v;
}
function checkStep(n,record){
 const B=BigInt(record.budget),N=BigInt(n),M=N-1n,square=N*N;
 const positions=Array.from({length:Math.ceil(n/2)},(_,i)=>{
   const counts=Array(n-1).fill(0);for(let j=0;j<n;j++)if(j!==i)counts[Math.abs(j-i)-1]++;
   counts.sort((a,b)=>b-a);
   const ascending=[];
   counts.forEach((k,j)=>{for(let z=0;z<k;z++)ascending.push(BigInt(j+1));});
   const A=[0n,...ascending],D=[...ascending,N],sum=s=>s.reduce((x,y)=>x+y,0n);
   const shift=root(BigInt(2*i)*B,1n,false),nat=sum(A);
   return {counts,A,D,nat,compMean:sum(D)>square-nat-shift?sum(D):square-nat-shift,h:i,weight:i*2+1===n?1n:2n};
 });
 const center=Array.from({length:n},(_,i)=>i).sort((i,j)=>Math.abs(2*i-n+1)-Math.abs(2*j-n+1)||i-j);
 let best=2n*UNIT,certificate=null;
 for(let cell=100;cell<400;cell++){
   const loC=BigInt(cell)*10000n,hiC=loC+10000n;
   let theta=0n,t=0n,U=UNIT;
   for(let step=0;step<20&&theta<UNIT;step++){
     let remain=N*(UNIT-theta);
     const weights=[];
     for(let j=0;j<n;j++){const x=remain<hiC-theta?remain:hiC-theta;weights.push(theta+x);remain-=x;}
     const ref=[];for(let i=0;i<n;i++)ref[center[i]]=weights[i];
     let q=0n,cut=0n;for(let i=0;i<n-1;i++){cut+=ref[i];q+=2n*cut*(N*UNIT-cut);}
     let minRow=null,maxRow=0n,inv=0n;
     for(const row of positions){
       let z=0,ss=0n;for(const m of row.counts){let total=0n;for(let j=0;j<m;j++)total+=weights[z++];ss+=total**2n;}
       let diff=M*ss-(N*UNIT-hiC)**2n;if(diff<0n)diff=0n;
       const deviation=root(diff*B,M,true);
       let left=0n,right=0n;
       for(let k=1;k<=row.h;k++){const it=BigInt(k),a=N*UNIT-2n*it*hiC,b=(N-2n*it)*theta,c=N*UNIT-2n*it*theta,d=(N-2n*it)*hiC;left+=a>b?a:b;right+=c<d?c:d;}
       const edge=N*M*UNIT/2n;
       let low=theta*row.nat,complement=theta*row.compMean;
       for(let j=0;j<n;j++){low+=(weights[j]-theta)*row.A[j];complement+=(weights[j]-theta)*row.D[j];}
       if(edge-right-deviation>low)low=edge-right-deviation;
       let high=square*UNIT-complement;
       if(edge-left+deviation<high)high=edge-left+deviation;
       if(minRow===null||low<minRow)minRow=low;if(high>maxRow)maxRow=high;
       const L=low/square;inv+=row.weight*((UNIT**2n+L-1n)/L);
     }
     for(let v of [q/(UNIT*N**3n),loC*minRow/(UNIT*square),N*UNIT**2n/inv])if(v>t)t=v;
     const upper=(maxRow+square-1n)/square;if(upper<U)U=upper;
     const next=t*UNIT/U;if(next<=theta)break;theta=next;
   }
   if(theta<UNIT){const S=t*UNIT**2n/(U*U);if(S<best){best=S;certificate={cell,t:String(t),upper:String(U)};}}
 }
 if(Number(best)!==record.squaredScaleMillionths||JSON.stringify(certificate)!==JSON.stringify(record.worst))throw Error("scale mismatch");
 const factorial=[1n];for(let i=1n;i<=8n;i++)factorial.push(factorial.at(-1)*i);
 function passes(L){const a=BigInt(L)*(256n*best-UNIT),b=256n*UNIT*N*N;let sum=0n;for(let j=0;j<=8;j++)sum+=factorial[8]/factorial[j]*a**BigInt(j)*b**BigInt(8-j);return 1000n*sum>1198n*factorial[8]*b**8n;}
 if(!passes(record.sufficientEnergy)||passes(record.sufficientEnergy-2))throw Error("energy mismatch");
}
function replay(row){
 let e=2*Math.ceil(55*row.n**2/200);
 for(const step of row.steps){if(step.budget!==e-2)throw Error("uncovered energy");checkStep(row.n,step);e=Math.min(e,step.sufficientEnergy);}
 if(e!==row.finalThreshold)throw Error("final energy");return {n:row.n,threshold:e,cells:300*row.steps.length};
}
module.exports={replay};
if(require.main===module)console.log(JSON.stringify(require("./reflection-scale-panel.json").map(replay),null,2));
