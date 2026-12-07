"use strict";
const p=5,M=3;
function check(x,msg){if(!x)throw Error(msg);}
function conv(a,b){return a.map((_,x)=>a.reduce((n,t,j)=>n+t*b[(x-j+p)%p],0n));}
const reverse=a=>a.map((_,z)=>a[(p-z)%p]),sum=a=>a.reduce((n,x)=>n+x,0n);
const words=Array.from({length:p**M},(_,t)=>Array.from({length:M},(_,j)=>Math.floor(t/p**j)%p));
function actualRow(seed,j,h){
  let state=seed;const rng=()=>{state=(1664525*state+1013904223)>>>0;return state/2**32;};
  const B=Array.from({length:p},()=>Array.from({length:p},()=>Array.from({length:p},()=>rng()<0.61?1:0)));
  return Array.from({length:p},(_,z)=>{let rect=0;for(let x=0;x<p;x++)for(let y=0;y<p;y++)rect+=
    B[x][y][z]*B[(x+j)%p][y][z]*B[x][(y+h)%p][z]*B[(x+j)%p][(y+h)%p][z];return BigInt(rect);});
}
let checked=0,periods=0,strict=0;
for(let k=1;k<=6;k++)for(const j of [1,2])for(let h=0;h<p;h++){
  const m=actualRow(k*1237,j,h),D=sum(m);if(D===0n)continue;
  const V=conv(conv(m,reverse(m)),reverse(m)),W=conv(m,V),Vs=V.map(t=>t*t);
  const individual=sum(conv(m,Vs).map((t,z)=>D*t-W[z]*W[z]));
  let actual=0n;
  for(const word of words){
    const weight=word.reduce((t,a)=>t*m[a],1n);
    const errorAt=Array.from({length:p},(_,x)=>sum(W.map((v,z)=>{
      const empirical=word.reduce((a,y)=>a+V[(z-x-y+2*p)%p],0n);
      return (D*empirical-BigInt(M)*v)**2n;
    })));
    actual+=weight*errorAt[0];
    for(let x=0;x<p;x++)for(let y=0;y<p;y++){
      const left=sum(W.map((v,z)=>(BigInt(M)*(W[(z+x-y+p)%p]-v))**2n));
      check(left<=2n*(errorAt[x]+errorAt[y]),'shared-translate Hilbert bound');
      periods++;if(left>0n)strict++;
    }
  }
  check(actual===D**BigInt(M)*BigInt(M)*individual,'weighted translated exact variance');checked++;
}
function digitEnergy(L,n){
  let a=[1n];
  for(let k=0;k<n;k++){
    const next=Array(a.length+L-1).fill(0n);let window=0n;
    for(let j=0;j<next.length;j++){
      if(j<a.length)window+=a[j];
      if(j>=L&&j-L<a.length)window-=a[j-L];
      next[j]=window;
    }
    a=next;
  }
  return sum(a.map(x=>x*x));
}
function gapCase(P,N,L){
  check(12n*BigInt(L)<N && 12n*BigInt(L)*(N+1n)<P,'digit no-wrap check');
  const E3=digitEnergy(L,3),E8=digitEnergy(L,8),E12=digitEnergy(L,12);
  const num=E3**2n*E12**2n*BigInt(L)**4n,den=E8**4n;
  check(num<=4096n*den,'small eightfold support ratio');
  const worstNoise=(64n<<43n)<P**2n;
  return {p:P.toString(),step:N.toString(),digitSide:L,ratioMillionths:Number((num*1000000n)/den),
    oneCorruptedPhysicalVertexFitsRelativeThreshold:worstNoise};
}
const digitExamples=[gapCase(65537n,256n,10),gapCase(16752653n,4093n,128),
  gapCase((1n<<61n)-1n,1n<<30n,2048)];
check(strict>0&&digitExamples[2].oneCorruptedPhysicalVertexFitsRelativeThreshold,'trivial examples');
const receipt={actualRectangleMarginals:checked,sharedEndpointComparisons:periods,
  comparisonsWithNonzeroPhysicalVariation:strict,digitExamples,allChecksPassed:true};
if(typeof module!=='undefined')console.log(JSON.stringify(receipt,null,2));
