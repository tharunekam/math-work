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
const N=110, G=[0,362,380,401,428,468,543,717,1234].map(v=>frac(v,100));
const L=[0,645,678,716,764,833,956,1230].map(v=>frac(v,100));
const m=N-12;
const insertion=div(times(m,m*m-1),24*N*N);
assert(le(plus(1,div(plus(frac(N,3),frac(8,N)),insertion)),G[8]),"deep replacement");
for(let r=7;r>=1;--r){
 const K=G[r],H=G[r+1],V=L[r];
 const main=plus(div(sub(1,K),2),div(times(K,sub(sq(K),1)),times(4,sub(sq(K),H))));
 const error=plus(div(plus(K,1,times(2,sub(H,1)),times(r,K)),N),
                  div(times(4,H,plus(1,K)),N*N));
 assert(le(plus(main,error),0) && sub(sq(K),H).x>0n,"ratio "+r);
 const av=plus(1,neg(div(V,4)),div(sub(H,1),V),
              div(plus(V,times(2,sub(H,1)),times(r,V)),N),div(times(4,H,V),N*N));
 assert(le(av,0),"unweighted sum "+r);
}
const eps=[frac(0)];
for(let r=1;r<=3;++r){
 const h=times(div(times(G[r+1],L[r]),N*(N-r)),
       plus(2+4*r,times(2,L[r+1],plus(1,div(times(4,G[r+2]),N-r-1)))));
 assert(sub(1,h).x>0n,"log derivative");eps[r]=div(h,sub(1,h));
}
const p=div(G[3],N-2);
const c=plus(times(eps[3],plus(3,times(16,p),times(16,sq(p)))),
             div(times(20,L[3],p),N),times(16,sq(p)));
const interior=times(sq(G[1]),plus(div(times(L[1],L[2],c),N),
                                    div(times(2,eps[2],G[2],L[1]),N-1)));
const boundaryExceptions=div(times(6,sq(G[1]),L[1],L[2],16,p),N*N);
const ends=times(div(times(2,L[1]),N),plus(eps[2],times(plus(1,eps[2]),div(times(8,G[2]),N-1))),
                 plus(1,div(times(2,L[1]),N)));
const integratedLoss=plus(div(eps[1],2),div(plus(interior,boundaryExceptions,ends),4));
assert(le(integratedLoss,frac(7,10)),"strict integrated margin 0.30");
function decimalCeiling(v,power){const d=10n**BigInt(power);return String((v.x*d+v.y-1n)/v.y)+"/"+String(d);}
console.log(JSON.stringify({N,ratioAndSummationInequalitiesChecked:14,
  relativeMinorChangeCeilings:eps.slice(1).map(v=>decimalCeiling(v,6)),
  integratedLossCeiling:decimalCeiling(integratedLoss,9),strictSurplus:"at least 3/10"},null,2));
