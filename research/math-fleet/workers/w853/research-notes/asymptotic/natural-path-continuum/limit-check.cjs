"use strict";
function gcd(a,b){if(a<0n)a=-a;while(b){const r=a%b;a=b;b=r;}return a;}
function q(a,b=1n){a=BigInt(a);b=BigInt(b);const g=gcd(a,b);return [a/g,b/g];}
function add([a,b],[c,d]){return q(a*d+b*c,b*d);}
function mul([a,b],[c,d]){return q(a*c,b*d);}
function div([a,b],[c,d]){return q(a*d,b*c);}
function lt([a,b],[c,d]){return a*d<b*c;}
const square=x=>mul(x,x);
function series(u){
 let phi=q(-1),v=q(1),den=q(1),w=q(1);
 for(let j=1;j<=36;j++){
  v=mul(v,j===1?u:mul(u,q(2*j-3,j*(2*j-1))));
  phi=add(phi,v);
  w=mul(w,mul(u,q(2,2*j-1)));den=add(den,w);
 }
 // For j≥37, both successive ratios are <1/30 at u<1; 1/29 bounds the sum of all omitted terms divided by the last included.
 if(!lt(u,q(1)))throw Error("u range");
 return {phi:[phi,add(phi,mul(v,q(1,29)))],den:[den,add(den,mul(w,q(1,29)))]};
}
const lo=q(92413887300458n,10n**14n),hi=q(92413887300461n,10n**14n),A=series(square(lo)),B=series(square(hi));
if(!lt(A.phi[1],q(0))||!lt(q(0),B.phi[0]))throw Error("root bracket");
const low=div(mul(q(8),square(square(lo))),B.den[1]),high=div(mul(q(8),square(square(hi))),A.den[0]);
const fLo=q(11912269861768n,10n**13n),fHi=q(11912269861773n,10n**13n);
if(!lt(square(fLo),low)||!lt(high,square(fHi)))throw Error("determinant enclosure");
console.log(JSON.stringify({terms:36,endpointsS:["0.92413887300458","0.92413887300461"],limitingNormalizedPermanent:["1.1912269861768","1.1912269861773"]},null,2));
