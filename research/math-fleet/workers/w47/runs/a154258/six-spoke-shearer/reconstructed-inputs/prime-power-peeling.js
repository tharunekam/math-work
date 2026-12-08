"use strict";
function gcd(a,b){return b===0n?a:gcd(b,a%b);}
function frac(a,b=1n){const g=gcd(a,b);return [a/g,b/g];}
function plus(a,b){return frac(a[0]*b[1]+a[1]*b[0],a[1]*b[1]);}
function mul(a,b){return frac(a[0]*b[0],a[1]*b[1]);}
function peelingBound(B,R,m,t){
 if(B<1n||R<2n||m<1n||t<2n||R<t*t*t||m>=2n*R)throw Error("invalid scale");
 const L=BigInt((2n*R*R/3n).toString(2).length-1);
 if(3n*(1n<<L)>2n*R*R)throw Error("log floor");
 const c=frac(10n+21n*B*R,10n*R*L),C=c[0]>c[1]?c:[1n,1n];
 const H=m*m+2n*m;
 const small=frac(2n*m,R),large=mul(C,plus(frac(8n,m),frac(2n*H,R)));
 const bad=mul(frac(t,t-1n),plus(small,large)),good=frac(bad[1]-bad[0],bad[1]);
 // Clear all denominators directly without the reduced-fraction arithmetic above.
 const cn=10n+21n*B*R,cd=10n*R*L,cn2=cn>cd?cn:cd;
 const D=(t-1n)*m*R*cd;
 const N=t*(2n*m*m*cd+cn2*(8n*R+2n*m*m*(m+2n)));
 if(N*bad[1]!==D*bad[0])throw Error("independent budget mismatch");
 return {base:String(B),cutoff:String(R),parameter:String(m),scale:String(t),
   log_floor:String(L),bad:bad.map(String),surviving_fraction:good.map(String),
   parts:{small:small.map(String),large:large.map(String)},strictly_positive:good[0]>0n};
}
if(require.main===module){
 const B=[7n,11n,13n,17n,19n,23n,29n,31n].reduce((a,b)=>a*b,1n);
 const r=peelingBound(B,5n*10n**26n,10n**9n,10n**8n);
 if(!r.strictly_positive)throw Error("failure");
 process.stdout.write(JSON.stringify(r,null,2)+"\n");
}
module.exports={peelingBound};
