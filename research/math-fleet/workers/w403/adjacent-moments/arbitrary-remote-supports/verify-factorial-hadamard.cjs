'use strict';
const assert=(ok,txt)=>{if(!ok)throw Error(txt);};
function unitTables(b){const m=2**b,J=[1];for(let j=1;j<m;j++)J.push(J.at(-1)*(j%2?j:1)%m);return {m,J};}
function crossChecks(){
 let rowPairs=0,negations=0;
 for(let b=2;b<=8;b++){
  const d=b-1,N=2**d,{m,J}=unitTables(b),flip=1+N;
  const U=Array.from({length:N},(_,a)=>Array.from({length:N},(_,z)=>{
    if(b===2)return a*z?3:1;
    let x=a+N*z,u=1;for(let i=0;i<d;i++){u=u*J[x%m]%m;x=Math.floor(x/2);}return u;
  }));
  for(let a=0;a<N;a++)for(let c=0;c<a;c++){
    const i=31-Math.clz32(a^c),w=2**i;rowPairs++;
    for(let z=0;z<N;z++)if(!(z&w)){
     assert((U[a][z]*U[c][z+w]-flip*U[a][z+w]*U[c][z])%m===0,'row pairing');
     negations++;
    }
  }
 }
 return {rowPairs,negations};
}
function energyChecks(){
 let tests=0;
 for(let b=3;b<=7;b++){
  const {m,J}=unitTables(b),d=b-1,N=m/2;
  for(const L of [d,d+1,2*d-1,2*d,2*d+1,3*d+2,24])for(const high of [0,5])for(const low of ['','1001','111010']){
   let f=1;for(let v=high;v;v=Math.floor(v/2))f=f*J[v%m]%m;
   let dist=new Map([[(high%m)*m+f,1n]]);
   for(const digit of '?'.repeat(L)+low){
    const next=new Map();
    for(const [key,count] of dist)for(const x of digit==='?'?[0,1]:[Number(digit)]){
      const w=(2*Math.floor(key/m)+x)%m,k=w*m+((key%m)*J[w]%m);
      next.set(k,(next.get(k)||0n)+count);
    }dist=next;
   }
   const counts=Array(m).fill(0n);
   for(const [key,count] of dist)counts[key%m]+=count;
   const energy=counts.reduce((s,n)=>s+n*n,0n);
   assert(BigInt(N)*energy-2n**BigInt(2*L)<=BigInt(N-1)*2n**BigInt(L+d),'Fourier energy');
   tests++;
  }
 }
 return {energyChecks:tests};
}
function averageEnergy(){
 let tests=0,conditioned=0;
 for(let b=3;b<=7;b++){
  const {m,J}=unitTables(b),d=b-1,N=m/2;
  for(const L of [1,d-1,d,d+1,2*d-1,2*d,2*d+1])for(const high of [0,5])for(const low of ['','101']){
   let start=1;
   for(let v=high;v;v=Math.floor(v/2))start=start*J[v%m]%m;
   let dist=new Map([[(high%m)*m+start,1n]]);
   for(let i=0;i<L;i++){const next=new Map();for(const [key,count] of dist)for(const x of [0,1]){
     const w=(2*Math.floor(key/m)+x)%m,k=w*m+((key%m)*J[w]%m);next.set(k,(next.get(k)||0n)+count);
   }dist=next;}
   let total=0n;
   for(let y=0;y<N;y++){
    const bins=Array(m).fill(0n),word=y.toString(2).padStart(d,'0')+low;
    for(const [key,count] of dist){let w=Math.floor(key/m),f=key%m;
      for(const ch of word){w=(2*w+Number(ch))%m;f=f*J[w]%m;}bins[f]+=count;}
    total+=bins.reduce((s,n)=>s+n*n,0n);conditioned++;
   }
   const NN=BigInt(N),X=1n<<BigInt(L);
   assert(NN*total===NN*(X*X+(NN-1n)*X),'averaged exact energy '+[b,L,high,low]);
   tests++;
  }
 }
 return {averagedIdentities:tests,conditionedHistograms:conditioned};
}
function replay(){return {...crossChecks(),...energyChecks(),...averageEnergy()};}
module.exports={replay};
if(require.main===module)console.log(JSON.stringify(replay(),null,2));
