"use strict";
// Exact rational checks for the uniform whole permutations in a displacement window.
function gcd(a,b){a=a<0n?-a:a;while(b){const c=a%b;a=b;b=c;}return a<0n?-a:a;}
function frac(x,y=1n){x=BigInt(x);y=BigInt(y);if(!y)throw Error("zero denominator");
 if(y<0n){x=-x;y=-y;}const d=gcd(x,y);return {x:x/d,y:y/d};}
function q(a){return typeof a==="object"?a:frac(a);}
function plus(...args){return args.map(q).reduce((a,b)=>frac(a.x*b.y+b.x*a.y,a.y*b.y),frac(0));}
function times(...args){return args.map(q).reduce((a,b)=>frac(a.x*b.x,a.y*b.y),frac(1));}
function neg(a){a=q(a);return frac(-a.x,a.y);}
function sub(a,b){return plus(a,neg(b));}
function div(a,b){b=q(b);return times(a,frac(b.y,b.x));}
function sq(a){return times(a,a);}
function le(a,b){return sub(a,b).x<=0n;}
function assert(test,label){if(!test)throw Error(label);}



const lo=frac(43,40), M=frac(64,25), k=frac(19,50), b0=frac(89,50), v=frac(207,50);
const H=plus(sq(M),times(M,v));
const one=frac(1), precision=10n**12n;
function up(x,d=precision){return frac((x.x*d+x.y-1n)/x.y,d);}
function out(x){const z=up(x,10n**9n);return Number(z.x)/Number(z.y);}
function pow(x,n){let y=one;for(let i=0;i<n;i++)y=times(y,x);return y;}
function domain(N,c) {
 return {T:div(2*N,times(N-1,lo)),b:plus(b0,times(sq(M),c)),eta:times(2,sq(M),sq(c))};
}
const cMax=frac(1,150);
{
 const N=1000,{T,b,eta}=domain(N,cMax);
 const sig=sub(sub(sub(1,frac(1,15)),times(4,cMax)),frac(4,N));
 assert(le(times(div(M,lo),plus(1,div(24,times(sig,sub(sq(sig),frac(1,N*N)))))),
           100),"uniform deep insertion");
 const den=sub(sub(1,eta),div(b,15));
 const A=div(plus(times(2,eta),div(b,15)),den);
 const B=div(plus(sub(1,k),eta,times(2,cMax,M,T),div(b,15)),den);
 assert(le(plus(div(A,sub(1,B)),times(99,pow(B,32))),11),"G through floor(n/30)");
 assert(le(plus(A,times(B,11)),11),"bootstrap for lower depths");
 const den2=sub(sub(1,eta),div(b,30));
 // Divide the Lipschitz recurrence by r+1. Use r>=1, (r+2)/(r+1)<=3/2.
 const E=div(plus(div(times(13,H),2*N),div(times(11,M,T),2),
              times(cMax,12,plus(div(times(v,T),2),times(2,sq(M)),
                                     times(M,T,1500)))),den2);
 assert(le(E,1000),"L_r <= 1000*(r+1)");
}
const results=[];
for(const [N,Q] of [[1000,320],[2000,210],[5000,165],[10000,152],[12000,150]]) {
 const c=frac(1,Q),{T,b,eta}=domain(N,c),V=sub(times(plus(M,lo),T),times(M,lo));
 const G={65:frac(100)};
 for(let r=64;r>=1;r--){
   const den=sub(sub(1,eta),div(times(r,b),N));
   const alpha=div(plus(times(2,eta),div(times(r,b),N)),den);
   const beta=div(plus(sub(1,k),eta,times(2,c,M,T),div(times(r,b),N)),den);
   G[r]=up(plus(1,alpha,times(beta,sub(G[r+1],1))));
 }
 let L=frac(17000);
 for(let r=15;r>=1;r--){
   const g=G[r+1],den=sub(sub(1,eta),div(times(r,b),N));
   const input=plus(div(times(plus(g,1),r,H),2*N),times(sub(g,1),M,T),
       times(c,g,plus(times(v,T),times(2,sq(M),r+1),times(M,T,L))));
   L=up(div(input,den));
 }
 const loss=plus(times(sub(sq(G[1]),1),M,sub(M,lo)),times(sq(G[1]),V,L));
 assert(le(loss,frac(113,100)),"strict surplus for "+N);
 results.push({nAtLeast:N,maxDisplacementDivisor:Q,scaledG1Ceiling:out(G[1]),
  scaledG2Ceiling:out(G[2]),nTimesAdjacentRelativeMinorChangeCeiling:out(L),
  totalLossCeiling:out(loss),baseline:"1849/1600"});
}
console.log(JSON.stringify({theorem:"Strict derivative from the natural path to any nonidentity band permutation in the indicated displacement window",bounds:results},null,2));
