"use strict";
const fs = require("fs");
function check(b,msg){ if(!b)throw new Error(msg); }
function gcd(x,y){ x=x<0n?-x:x; while(y){const r=x%y;x=y;y=r;} return x; }
function q(x,y=1n){if(Array.isArray(x))return x;x=BigInt(x);y=BigInt(y);if(y<0n){x=-x;y=-y;} const g=gcd(x,y);return [x/g,y/g];}
function add(a,b){a=q(a);b=q(b);return q(a[0]*b[1]+a[1]*b[0],a[1]*b[1]);}
function mul(...xs){return xs.map(x=>q(x)).reduce((a,b)=>q(a[0]*b[0],a[1]*b[1]),q(1));}
function div(a,b){b=q(b);return mul(a,q(b[1],b[0]));}
function sub(a,b){return add(a,mul(-1,b));}
function le(a,b){return sub(a,b)[0]<=0n;}
function power(a,k){a=q(a);return q(a[0]**BigInt(k),a[1]**BigInt(k));}
function sqrtup(a){a=q(a);const base=1000000000n;let l=0n,h=base;
 while(h*h*a[1]<a[0]*base*base)h*=2n;
 while(h-l>1n){const y=(l+h)/2n;if(y*y*a[1]<a[0]*base*base)l=y;else h=y;}return q(h,base);}
function decimal(a){a=q(a);return Number((a[0]*1000000000n+a[1]-1n)/a[1])/1e9;}

function profileGram(profile){
 const fine=profile.values.map(BigInt),M=1024,N=BigInt(M),U=2000000n;
 check(fine.length===4096&&profile.units===1000000,"profile grid");
 const w=Array.from({length:M},(_,i)=>fine[4*i+1]+fine[4*i+2]),T=N*U*U;
 let block=[];
 for(let a=0;a<128;a++)block.push(fine.slice(32*a,32*a+32).reduce((x,y)=>x<y?y:x,0n)+480n);
 let raw=0n;
 for(let i=0;i<128;i++)for(let j=0;j<128;j++){
   const top=block[i]*block[j]*BigInt(Math.abs(i-j)+1);
   if(top>raw)raw=top;
 }
 check(le(q(raw,128n*1000000n**2n),q(18,10)),"continuous raw kernel amplitude");
 function pref(f){const a=[0n];for(let i=0;i<M;i++)a.push(a[i]+f(w[i],BigInt(i)));return a;}
 const h=pref(x=>x),j=pref((x,i)=>x*i),u=pref(x=>x*x),
  v=pref((x,i)=>x*x*i),z=pref((x,i)=>x*x*i*i);
 const rows=w.map((x,k)=>{const i=BigInt(k);return x*(2n*(i*h[k]-j[k])+j[M]-i*h[M]);});
 let second=0n,fourth=0n;
 for(let i=0;i<M;i++)for(let k=i;k<M;k++){
   const s=BigInt(i+k),p=BigInt(i*k),mult=i===k?1n:2n;
   const d=z[M]-s*v[M]+p*u[M]-2n*(z[k]-z[i]-s*(v[k]-v[i])+p*(u[k]-u[i]));
   const g=N*T*T-T*(rows[i]+rows[k])+w[i]*w[k]*d;
   const a=T-w[i]*w[k]*BigInt(k-i);
   second+=mult*a*a;fourth+=mult*g*g;
 }
 return {M,kernelCap:q(raw,128n*1000000n**2n),s2:q(second,N**2n*T**2n),s4:q(fourth,N**4n*T**4n)};
}
function thresholds(gram,n,sigma,four,lambda,r){
 const N=BigInt(n),M=BigInt(gram.M),res=add(q(1254,1000000000),q(255n*29n,800n*N*N)),
  eps=div(mul(q(577,100),res),sub(1,res)),base=div(mul(2,eps),sub(1,mul(2,eps)));
 check(le(mul(gram.kernelCap,add(1,base)),2),"true kernel amplitude");
 const cost=add(mul(707,q(1,8),add(q(1,N*N),q(1,M*M))),mul(base,add(1,res)));
 const t2=add(gram.s2,mul(2,cost)),t4=add(gram.s4,mul(4,cost));
 check(le(t2,sigma)&&le(t4,four)&&le(four,power(lambda,4)),"uniform moment bounds at "+n);
 const root=sqrtup(sigma),scale=sqrtup(q(1,n)),c=[q(1)],p=[q(1)],dd=[q(1)];
 let fac=q(1),fall=q(1),sum=q(1);
 for(let k=1;k<=r;k++){
  let a=q(0),pow=q(1);for(let j=2;j<=k;j++){a=add(a,mul(root,pow,c[k-j]));pow=mul(pow,scale);}
  c[k]=div(a,k);p[k]=k%2?q(0):div(mul(root,p[k-2]),k);
  fac=mul(fac,k,q(n,n-k+1));fall=mul(fall,q(n,n-k+1));
  if(k%2===0){
   const h=k/2;let L=mul(sigma,dd[h-1]);for(let j=2;j<=h;j++)L=add(L,mul(four,power(lambda,2*j-4),dd[h-j]));
   dd[h]=div(L,k);sum=add(sum,add(mul(fac,sub(power(c[k],2),power(p[k],2))),mul(fall,dd[h])));
  }
 }
 const d=r+2,L=q(562,1000),tail=div(mul(q(272,100),q(219,100),sqrtup(d),power(L,d)),sub(1,mul(power(L,2),sqrtup(q(d+2,d)))));
 return {minimumOrder:n,profileLogErrorUpper:decimal(eps),trace2Upper:decimal(t2),trace4Upper:decimal(t4),
   opCap:decimal(lambda),degree:r,newtonLowDegreeUpper:decimal(sum),tailUpper:decimal(tail),stochasticPermanentUpper:decimal(add(sum,tail))};
}
function verify(profile){
 const gram=profileGram(profile),caps=[
   [700,31189,6720,510,34],[1000,31148,6639,508,34],[1500,31126,6595,507,34],[3000,31113,6569,507,34]
 ];
 return {coarseGram:{dimension:gram.M,continuousRawUpper:decimal(gram.kernelCap),
  trace2Upper:decimal(gram.s2),trace4Upper:decimal(gram.s4)},uniform:caps.map(([n,a,b,c,r])=>thresholds(gram,n,q(a,100000),q(b,100000),q(c,1000),r))};
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(JSON.parse(fs.readFileSync(process.argv[2],"utf8"))),null,2));
