'use strict';
const assert=require('node:assert/strict');
function run(){
 function gcd(a,b){while(b){const r=a%b;a=b;b=r}return a}
 const mod=(a,b)=>(a%b+b)%b;
 let cases=0,neededResidueCorrection=0,largestOrder=0,largestBuffer=0,denseClouds=0;
 const seen=new Set;
 for(let code=0;code<3**8;code++){
  const C=[[],[]];let m=code;
  for(let x=0;x<8;x++){let v=m%3;m=Math.floor(m/3);if(v)C[v-1].push(x)}
  if(C.some(x=>!x.length))continue;
  const dd=C.flatMap(v=>v.map(x=>x-v[0])),d=dd.reduce(gcd,0);if(!d)continue;
  const Q=C.map(v=>v.map(x=>(x-v[0])/d)),T=Math.max(...Q.flat());
  const key=JSON.stringify(Q);if(seen.has(key))continue;seen.add(key);
  for(const [u,v] of [[0,0],[0,1],[1,1]]){
   const S=[...new Set(Q[u].flatMap(x=>Q[v].map(y=>x+y)))];
   const U=[...new Set(S.map(x=>mod(x-S[0],T)))];
   const g=U.reduce(gcd,T),rSize=T/g;
   let k=0,H=new Map([[0,0]]);
   while(H.size<rSize){
     const nH=new Map;
     for(const [z,sum] of H)for(const s of S){const j=mod(z+s-S[0],T);if(!nH.has(j))nH.set(j,sum+s)}
     H=nH;k++;assert(k<=2*T/U.length+1);
   }
   let D=new Map([[0,[]]]),queue=[0];
   for(let l=0;l<queue.length;l++){
    const z=queue[l];for(const sites of Q)for(const x of sites){
     const w=mod(z+x,g);if(!D.has(w)){D.set(w,D.get(z).concat(x));queue.push(w)}
    }
   }
   assert.equal(D.size,g);
   const P=[...D.values()].reduce((s,v)=>s+v.length,0);
   assert(P<=g*(g-1));const ell=2*k+P;
   const B=[];
   for(let r=0;r<T;r++){
    const cos=mod(r-k*S[0],g),add=D.get(cos).reduce((a,b)=>a+b,0);
    const s=H.get(mod(r-k*S[0]-add,T));assert(s!==undefined);
    const w=s+add,quot=(w-r)/T;
    assert(Number.isInteger(quot)&&quot>=0&&quot<=ell);
    B.push(w+(ell-quot)*T);assert.equal(B.at(-1),r+ell*T);
   }
   for(let r=0;r<T;r++)for(const x of Q.flat()){
    const a=r+x,c=a>=T?1:0;assert.equal(B[r]+x,B[a%T]+c*T);
   }
   if(g>1)neededResidueCorrection++;
   if(S.length>=T/2)denseClouds++;
   cases++;largestOrder=Math.max(largestOrder,k);largestBuffer=Math.max(largestBuffer,2*ell+2);
  }
 }
 return {normalizedTwoColourRows:seen.size,sourcePatterns:cases,neededResidueCorrection,denseClouds,largestActualCyclicAdditionOrder:largestOrder,largestActualTestArity:largestBuffer};
}
if(typeof module!=='undefined' && module.exports){module.exports=run;if(require.main===module)console.log(JSON.stringify(run(),null,2));}