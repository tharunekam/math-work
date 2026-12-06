"use strict";
function bandMarginals(f) {
  const n=f.length, cap=2**n, rank=new Uint8Array(cap), bitIndex=new Uint8Array(cap);
  for(let i=0;i<n;i++)bitIndex[1<<i]=i;
  for(let i=1;i<cap;i++)rank[i]=rank[i&(i-1)]+1;
  const F=Array(cap).fill(0n),G=Array(cap).fill(0n), b=Array(n).fill(0n);
  const A=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>BigInt(f[Math.abs(i-j)])));
  F[0]=1n;for(let m=1;m<cap;m++){
    const i=rank[m]-1;let sum=0n;
    for(let t=m;t;t&=t-1){const p=t&-t;sum+=A[i][bitIndex[p]]*F[m^p];}
    F[m]=sum;
  }
  G[cap-1]=1n;for(let m=cap-2;m>=0;m--){
    const i=rank[m];let sum=0n;
    for(let t=(cap-1)^m;t;t&=t-1){const p=t&-t,j=bitIndex[p],z=A[i][j]*G[m^p];
      sum+=z;b[Math.abs(i-j)]+=F[m]*z;}
    G[m]=sum;
  }
  if(F[cap-1]!==G[0]||b.reduce((x,y)=>x+y)!==BigInt(n)*G[0])throw Error("band marginal sum");
  return {p:G[0],b};
}
const ONE=1n<<80n;
function logBounds(a,b=1n) {
  if(a<=0n||b<=0n)throw Error("positive logs");
  if(a===b)return [0n,0n];
  if(a<b){const [x,y]=logBounds(b,a);return [-y,-x];}
  let k=0;while(a>=2n*b){b*=2n;k++;}
  // log(a/b)=2*(z+z^3/3+...), z=(a-b)/(a+b)<=1/3.
  function near(num,den) {
    let x=num-den,y=num+den,l=0n,m=x,h=y;
    for(let j=0;j<32;j++){
      l+=2n*ONE*m/(BigInt(2*j+1)*h);
      m*=x*x;h*=y*y;
    }
    // The omitted tail is below 1/ONE at z<=1/3. Each retained term loses less than 1/ONE.
    return [l,l+33n];
  }
  const [lo,hi]=near(a,b),[l2,h2]=near(2n,1n);return [lo+BigInt(k)*l2,hi+BigInt(k)*h2];
}
function floorDiv(a,b){return a>=0n?a/b:-((-a+b-1n)/b);}
const SLOPE=1<<17, LOG=1<<22, TOTAL=SLOPE*LOG;
const cachedLogs=new Map();
function intLog(a){const key=String(a);if(!cachedLogs.has(key))cachedLogs.set(key,logBounds(BigInt(a)));return cachedLogs.get(key);}
function reference(g,natural){
  const n=g.length,{p,b}=bandMarginals(g),logP=logBounds(p,natural);
  let q=p*logP[0];for(let d=1;d<n;d++)q-=b[d]*intLog(g[d])[1];
  // Coefficients and logarithms are rounded downward. All legal labels are at least one.
  const c=Number(floorDiv(q*BigInt(TOTAL),ONE*p)), slope=b.map(x=>Number(x*BigInt(SLOPE)/p));
  const order=Array.from({length:n-1},(_,i)=>i+1).sort((i,j)=>slope[j]-slope[i]||i-j);
  return {c,slope,order,profile:g.slice()};
}
function makeBank(n){
 const id=Array.from({length:n},(_,d)=>d),p=bandMarginals(id).p;
 const raw=[reference(id,p),reference(id.map(d=>d?1:0),p)];
 for(const h of [1,2,3,4,5,6,7])raw.push(reference(id.map(d=>d?Math.round(100*Math.pow(d,h/8)):0),p));
 const first=[];for(let d=1;d<n;d++){let w=2;first[d]=reference(id.map(i=>!i?0:i===d?1:w++),p);}
 return {n,p:String(p),raw,first,log:Array.from({length:n},(_,v)=>v?Number(intLog(v)[0]*BigInt(LOG)/ONE):0)};
}
module.exports={bandMarginals,logBounds,reference,makeBank,SLOPE,LOG,TOTAL};