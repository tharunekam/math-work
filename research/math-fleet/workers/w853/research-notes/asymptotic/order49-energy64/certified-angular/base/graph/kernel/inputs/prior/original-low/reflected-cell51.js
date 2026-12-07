"use strict";
function floor(a,b){return a>=0n?a/b:-((-a+b-1n)/b);}
function gcd(a,b){while(b){let t=a%b;a=b;b=t;}return a<0n?-a:a;}
function q(a,b=1n){if(Array.isArray(a))return a;a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b;}if(!b)throw Error("denominator");const g=gcd(a,b);return [a/g,b/g];}
function add(...xs){return xs.map(x=>q(x)).reduce(([a,b],[c,d])=>q(a*d+b*c,b*d),q(0));}
function mul(...xs){return xs.map(x=>q(x)).reduce(([a,b],[c,d])=>q(a*c,b*d),q(1));}
function sub(a,b){return add(a,mul(-1,b));}
function div(a,b){let [x,y]=q(b);return mul(a,q(y,x));}
function max(a,b){return sub(a,b)[0]>=0n?q(a):q(b);}
function min(a,b){return sub(a,b)[0]<=0n?q(a):q(b);}
function sq(a){return mul(a,a);}
function sqrtUp(a){const [u,v]=q(a),G=1000000000n;if(u<0n)throw Error("sqrt");let l=0n,h=G;while(h*h*v<u*G*G)h*=2n;while(h-l>1n){let m=(l+h)/2n;if(m*m*v<u*G*G)l=m;else h=m;}return q(h,G);}
function expLow(x){let term=q(1),s=term;for(let k=1;k<=6;k++){term=div(mul(term,x),k);s=add(s,term);}return s;}
function bound(packet,L,lo,hi,y,centralSmall=false) {
 const {proj:v,P,shifts}=packet,n=BigInt(packet.n),unit=1000000000n,h=q(L,n*n),K=q(v.normSquaredUpper,unit),M=q(v.maxEntry,unit);
 const t=max(sub(y.vmax,1),sub(1,y.vmin)),u=div(y.deltaSq,n),su=sqrtUp(u),eta=min(sqrtUp(div(mul(q(2555,100),h),n)),sqrtUp(mul(q(hi,1000000),h)));
 const minus=add(mul(t,q(2544,1000),add(q(2917,1000),q(1104,1000)),h),div(add(mul(y.maxRow,y.deltaSq),mul(q(2544n**2n,1000000),h)),2));
 const err=add(div(mul(q(v.gradientMeanUpper,unit),minus),n),mul(q(v.gradientDeviation,unit),su),mul(q(501,1000),M,u),mul(eta,add(mul(add(M,sqrtUp(K)),su),mul(M,u))));
 let lag=q(v.minimumLag*L,2n*n**3n*unit);for(let k=0;k<shifts.length;k++){const s=BigInt(shifts[k]);lag=max(lag,q(BigInt(P[L][k])+s*BigInt(s>=0?lo:hi)*BigInt(L),unit*n**3n));}
 const beta=sub(add(q(v.baseLower,unit),lag),err);
 if(beta[0]<=0n)throw Error("projection sign");
 const a2=div(mul(n,sq(beta)),mul(2,K)),m=n/2n,loss=centralSmall?q(49,400):q(1,4);
 let F=q(1),best=q(1);for(let j=0n;j<m;j++){const s=div(F,2n*m-2n*j-1n);
 best=max(best,add(sub(F,mul(j,s)),div(mul(s,a2),add(1,s)),mul(-1,s,loss)));F=add(F,s);}
 if(centralSmall)best=min(best,q(119,100));
 const ans=mul(best,expLow(mul(h,sub(y.gain,q(1,256)))));return Number(floor(ans[0]*10000000n,ans[1]));
}
module.exports={bound};
