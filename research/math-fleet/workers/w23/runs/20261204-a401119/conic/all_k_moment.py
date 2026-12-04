"use strict";
function bitDegree(a){return 31-Math.clz32(a);}
function polyRem(a,b){while(a && bitDegree(a)>=bitDegree(b))a^=b<<(bitDegree(a)-bitDegree(b));return a;}
function polyGcd(a,b){while(b){const r=polyRem(a,b);a=b;b=r;}return a;}
function mul(a,b,p){const top=1<<bitDegree(p);let v=0;while(b){if(b&1)v^=a;b>>>=1;a<<=1;if(a&top)a^=p;}return v;}
function pow(a,e,p){let v=1;while(e){if(e&1)v=mul(v,a,p);a=mul(a,a,p);e>>>=1;}return v;}
function isIrreducible(p){const n=bitDegree(p);let x=2;for(let i=1;i<=n;i++){x=mul(x,x,p);if(i<=Math.floor(n/2)&&polyGcd(x^2,p)!==1)return false;}return x===2;}
function gcd(a,b){return b?gcd(b,a%b):a;}
function absTrace(x,m,p){let z=0;for(let i=0;i<m;i++){z^=x;x=mul(x,x,p);}if(z!==0&&z!==1)throw Error("absolute trace");return z;}
function check(m,k){const q=2**m,n=2*m,Q=q*q,s=2**k,g=gcd(k,m),r=m/g,h=2**g;
 let p=(1<<n)|1;while(!isIrreducible(p))p+=2;
 const D=new Uint32Array(Q),maps=new Map();let diag=0;
 for(let x=0;x<Q;x++){const t=x^pow(x,q,p),b=pow(x,q+s+1,p)^pow(x^1,q+s+1,p);
 D[b]++;if(!maps.has(t))maps.set(t,new Map());const a=maps.get(t);a.set(b,(a.get(b)||0)+1);}
 const A=[];for(const [t,a] of maps){const b=a.keys().next().value,R=b^pow(b,q,p);if(R!==mul(t^1,pow(t,s,p),p))throw Error("relative trace");
 for(const [b,v] of a){if((b^pow(b,q,p))!==R)throw Error("mixed trace");diag+=v*v;}A.push([t,R,a]);}
 let directions=0,bad=0,transverse=0,exception=0;for(const [t,R,a] of A)for(const [v,S,b] of A)if(t!==v&&R===S){directions++;let count=0;for(const [c,j] of a)count+=j*(b.get(c)||0);
 const d=t^v;if(pow(d,s,p)===d){bad++;const e=absTrace(pow(d,q-2,p),m,p)?2*q:0;if(count!==e)throw Error("special cosets");exception+=count;}else{if(count!==q)throw Error("transverse");transverse+=count;}}
 const full=D.reduce((a,v)=>a+v*v,0),expected=4*q*q-(m%2?0:(r%2?2*h:h*(h+1))*q);
 if(full!==expected||full!==diag+transverse+exception||diag!==q*(3*q-h)||directions!==q-(r%2?0:h)||bad!==(r%2?h:h*(h-1)))throw Error(JSON.stringify({m,k,full,expected,diag,directions,bad}));
 return {m,k,g,h,q,primitive_not_required_modulus:p,diagonal:diag,directionPairs:directions,specialPairs:bad,ordinaryContribution:transverse,specialContribution:exception,fullMoment:full};}
function run(){const out=[];for(let m=1;m<=8;m++)for(let k=1;k<=2*m;k++)out.push(check(m,k));return out;}
console.log(run().map(v=>JSON.stringify(v)).join("\n"));
