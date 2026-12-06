"use strict";
// Exact rational checks for the uniform n>=110 nearest-band estimate.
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

function power(a,k) {let o=frac(1);for(let i=0;i<k;++i)o=times(o,a);return o;}
const N=110000, g=frac(31,10), L=frac(28,5);
const m=N-250,I=div(times(m,sub(sq(m),1)),times(24,N,N));
assert(le(plus(1,div(plus(frac(N,3),frac(8,N)),I)),10),"deep insertion");
const schedule=[[245,frac(21,4),10],[244,4,frac(21,4)],[243,frac(7,2),4],
 [242,frac(33,10),frac(7,2)],[241,frac(16,5),frac(33,10)],
 [240,g,frac(16,5)],[239,g,g]];
for(const [r,K,H] of schedule) {
 const main=plus(div(sub(1,K),2),div(times(K,sub(sq(K),1)),times(4,sub(sq(K),H))));
 const err=plus(div(times(r,K),N),div(times(H,plus(div(K,4),times(4,plus(1,K)))),N*N));
 assert(le(plus(main,err),0),"ratio "+r);
}
const ltest=plus(1,neg(div(L,4)),div(sub(g,1),L),div(times(239,L),N),
                 div(times(g,plus(div(L,4),times(4,L))),N*N));
assert(le(ltest,0),"unweighted sum");
const overlapLower=div(sub(sub(sub(frac(N,8),frac(1,2)),frac(8,N)),240),
                       times(g,plus(frac(N,2),frac(4,N))));
assert(le(frac(1,13),overlapLower),"overlap contraction");
const p0=div(times(g,L),N-240);
const E=plus(times(3,power(frac(12,13),235)),div(times(26,p0),sub(1,p0)));
function expMinusOneUpper(x){assert(sub(1,x).x>0n,"exp bound");return div(x,sub(1,x));}
const p=div(g,N-2),qq=div(g,N-1);
const interior=plus(times(sq(g),sq(L),plus(div(plus(expMinusOneUpper(times(5,E)),times(12,p)),4),
                                         div(plus(times(8,p),times(64,sq(p))),N))),
                    div(times(2,sq(g),g,L),N-1));
const boundary=times(sq(g),L,plus(expMinusOneUpper(times(frac(3,2),E)),times(9,qq)));
const loss=plus(interior,boundary);
assert(le(loss,frac(197,100)),"positive derivative margin");
function ceil(v,k){const d=10n**BigInt(k);return String((v.x*d+v.y-1n)/v.y)+"/"+String(d);}
console.log(JSON.stringify({N,largestDeletionDepth:246,cofactorRatioThrough240:"31/10",
  unweightedSumThrough239:"28/5",overlapLower:"1/13",logCrossRatioCeiling:ceil(E,10),
  interiorLoss:ceil(interior,9),boundaryLoss:ceil(boundary,9),totalLoss:ceil(loss,9),
  availableEndpointMass:"2"},null,2));
