"use strict";
// Exact rational checks for the uniform n>=1000 scaled adjacent-band estimate.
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


const N=1000, depth=65, lo=frac(43,40), M=frac(64,25), slope=frac(207,50);
const b0=frac(89,50), rawOverlap=frac(19,50);
const b=plus(b0,div(sq(M),N)), h=div(times(2,sq(M)),N);
const insertionCount=N-depth-4;
const insertion=div(times(insertionCount,sub(sq(insertionCount),1)),times(24,N,N));
assert(le(times(div(M,lo),plus(1,div(N,insertion))),100),"depth 65 initial ratio");
const G={};G[depth]=frac(100);
const precision=10n**12n;
function up(x,k=precision){return frac((x.x*k+x.y-1n)/x.y,k);}
for(let r=depth-1;r>=1;r--){
 const dropped=times(r,b), pert=div(times(8,sq(M)),N);
 const T=div(plus(N,h),sub(sub(N,h),dropped));
 const K=div(sub(sub(times(N,rawOverlap),pert),dropped),plus(N,h));
 assert(le(0,K)&&le(K,1)&&le(1,T),"nonempty rows and valid overlap "+r);
 G[r]=up(times(T,plus(1,times(sub(1,K),sub(G[r+1],1)))));
}
const mean=div(2*N,times(N-1,lo));
const second=sub(times(plus(M,lo),mean),times(M,lo));
const colTV=plus(times(2,M,mean),div(times(8,sq(M)),N));
const taggedMax=plus(sq(M),times(M,slope));
const e1=times(sub(sq(G[1]),1),M,sub(M,lo));
const renorm=div(sq(G[1]),sub(1,div(plus(h,b),N)));
const e2=times(renorm,plus(
 div(times(plus(G[2],1),plus(times(taggedMax,second),div(times(8,sq(sq(M))),N))),2*N),
 div(times(sub(G[2],1),second,colTV),2)
));
const total=plus(e1,e2);
assert(le(total,frac(539,1000))&&le(frac(617,1000),sub(sq(lo),total)),"strict all-bands margin");
function display(x,d=9){return Number(up(x,10n**BigInt(d)).x)/Number(up(x,10n**BigInt(d)).y);}
console.log(JSON.stringify({minOrder:N,depth,sourceProfile:{scaleLower:"43/40",scaleUpper:"64/25",
 distanceEntryMax:"89/50",overlapLower:"19/50",gradientMax:"207/50"},scaledDeletionRatioCeilings:[display(G[1]),display(G[2])],
 naturalWeightErrorCeiling:display(e1),adjacentCofactorErrorCeiling:display(e2),
 totalErrorCeiling:display(total),endpointBaseline:"1849/1600",strictMarginLower:".617"},null,2));
