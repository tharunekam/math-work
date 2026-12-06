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
 const N=1000n,K=BigInt(profile.cells),G=BigInt(profile.units),a=profile.values.map(BigInt);
 const mass=div(a.reduce((x,y)=>x+y*y,0n),K*G*G);
 const rawMoment=div(a.reduce((x,y,i)=>x+y*y*(BigInt(2*i+1)-K)**2n,0n),4n*K**3n*G**2n);
 const rawCorrection=div(mass,12n*K*K);
 const eps=mul(2,"2.55",".00048"),correction=div(1,sub(1,".0002"));
 const A=mul(correction,add(mass,eps,q(116,8n*N*N)));
 const F=mul(correction,add(rawMoment,rawCorrection,div(eps,12),q(65,8n*N*N)));
 less("mean square scale",A,"3.65");less("central square moment",F,".181");
 let worst=q(0),arg=0,upperA=q(0);
 for(let i=0;i<a.length;i++){
  const far=BigInt(Math.max(Math.abs(2*i-a.length),Math.abs(2*i+2-a.length)));
  const height=mul(q(a[i]+480n,G),div(1,sub(1,".0001")));
  const value=mul(pow(height,2),add(mul(A,pow(q(far,2n*K),2)),F));
  if(sub(value,worst)[0]>0n){worst=value;arg=i;}
 }
 less("maximum scaled row squared norm times n",worst,"1.40");
 const [u,v]=worst;return{minimumOrder:1000,profileCells:a.length,worstCell:arg,upperRoundedTo9Decimals:Number((u*1000000000n+v-1n)/v)/1e9,checks};
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(JSON.parse(require("fs").readFileSync(process.argv[2],"utf8"))),null,2));
