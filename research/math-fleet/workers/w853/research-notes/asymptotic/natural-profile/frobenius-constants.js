"use strict";
// Exact rational replay of the finite constants in cutoff-28000000.md.
function gcd(a,b){if(a<0n)a=-a;while(b){const t=a%b;a=b;b=t;}return a;}
function q(x,den=1n){if(Array.isArray(x))return x;let s=String(x),[a,b=""]=s.split(".");let n=BigInt(a+b),d=10n**BigInt(b.length)*BigInt(den),g=gcd(n,d);return[n/g,d/g];}
function add(...xs){return xs.map(x=>q(x)).reduce(([a,b],[c,d])=>q(a*d+b*c,b*d),[0n,1n]);}
function mul(...xs){return xs.map(x=>q(x)).reduce(([a,b],[c,d])=>q(a*c,b*d),[1n,1n]);}
function inv(x){const[a,b]=q(x);return q(b,a);}
function sub(a,b){return add(a,mul(-1,b));}
function div(a,b){return mul(a,inv(b));}
function pow(a,k){const[b,c]=q(a);return q(b**BigInt(k),c**BigInt(k));}
const checks=[];function less(name,u,v){const[x,y]=sub(v,u);if(x<=0n||y<=0n)throw Error(name);checks.push(name);}

function verify(profile){
 const M=BigInt(profile.cells),G=BigInt(profile.units),N=131072n,grid=32768n,u=profile.values.map(BigInt);
 let square=0n,moment=0n;
 for(let i=0;i<u.length;i++){const a=u[i]**2n,z=2n*BigInt(i)+1n-M;square+=a;moment+=a*(3n*z*z+1n);}
 const a=q(square,M*G*G),b=q(moment,12n*M*M*M*G*G);
 const tv=mul(2,sub(pow("2.55",2),pow("1.08",2)));
 less("mass BV",add(a,div(tv,grid)),"3.645");less("second moment BV",add(b,div(add(div(tv,4),div(pow("2.55",2),2)),grid)),".1801");
 less("Frobenius with exponential error",mul(2,"3.645",".1801",div(1,sub(1,".032"))),"1.36");
 const c2=pow(q(64,63),2),eps=q(1,256),l=q(".62");
 less("largest quadratic cost",add(mul(2,eps,l),mul(c2,pow(l,2))),".402");
 less("sum of quadratic costs",add(mul(2,eps),mul(c2,".36")),".38");
 function expLo(x,count){let term=q(1),sum=q(1);for(let i=1;i<=count;i++){term=div(mul(term,x),i);sum=add(sum,term);}return sum;}
 function expHi(x,count){let t=q(1);for(let i=1;i<=count+1;i++)t=div(mul(t,x),i);
 return add(expLo(x,count),div(t,sub(1,div(x,count+2))));}
 less("log(1/(1−.402))/.402 < 1.281",inv(sub(1,".402")),expLo(mul(".402","1.281"),8));
 less("good determinant",expHi(mul(q(1,2),"1.281",".38"),8),"1.276");
 less("bad tilt determinant",pow(q(100,38),50),pow(5,31));
 less("bad maximum exponent",170,div(N,768));less("bad radius exponent",q(899,100),q(9n*N,2n*256n**2n));
 less("e above 2.6",q(13,5),expLo(1,3));
 less("combined exceptional contribution",add(div(5n*N,pow(q(13,5),170)),div(5,pow(q(13,5),9))),".002");
 less("new large-displacement threshold",q(128,100),expLo(q(66,256),8));
 return {integralScaleSquaredNumerator:String(a[0]),integralScaleSquaredDenominator:String(a[1]),integralCentralMomentNumerator:String(b[0]),integralCentralMomentDenominator:String(b[1]),checks};
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(JSON.parse(require('fs').readFileSync(process.argv[2],"utf8"))),null,2));
