"use strict";
function quarticPeriod(dText,base,pool,method){
 const d=BigInt(dText),B=BigInt(base),N=(B**64n+1n)/2n,C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n),bound=(39937n**64n+1n)/2n+1n;
 const norm=x=>(x%N+N)%N,gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a},pow=(a,k,m)=>{let x=1n;while(k){if(k%2n)x=x*a%m;a=a*a%m;k/=2n}return x},root=n=>{if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){const y=(x+n/x)/2n;if(y>=x)return x;x=y;}};
 if(d%4n!==1n)throw Error("quartic modulus must be one mod four");
 let nz=2n;while(nz<1000n&&pow(nz,(d-1n)/2n,d)!==d-1n)nz++;if(nz>=1000n)throw Error("no explicit square root");let s=pow(nz,(d-1n)/4n,d),r1=d,r2=s;if(s*s%d!==d-1n)throw Error("sqrt(-1) failed");if(r2>d/2n)r2=d-r2;
 while(r2*r2>d)[r1,r2]=[r2,r1%r2];let a=r2,b2=root(d-r2*r2);if(a%2n===0n)[a,b2]=[b2,a];if(a*a+b2*b2!==d||b2%2n)throw Error("bad Gaussian representation "+d);const b=b2/2n,eps=d%8n===1n?1n:-1n,L=eps*d,K=d*b*b;
 let E=C**20n*pool.reduce((v,q)=>v*BigInt(q),1n);for(const p of [2n,10321n,13313n,39937n,1238926361552897n,93461639715357977769163558199606896584051237541638188580280321n]){let z=1n;while(z*p<=bound)z*=p;E*=z;}
 function mul(u,v){const z=Array(7).fill(0n);for(let i=0;i<4;i++)for(let j=0;j<4;j++)z[i+j]+=u[i]*v[j];for(let k=6;k>=4;k--){z[k-2]+=L*z[k];z[k-4]-=K*z[k];}return z.slice(0,4).map(norm);}
 let vol=[1n,0n,0n,0n];const x=[2n,1n,0n,0n];if(method==="binary"){for(const h of E.toString(2)){vol=mul(vol,vol);if(h==="1"){const [t,u,v,w]=vol;vol=[norm(2n*t-K*w),norm(t+2n*u),norm(u+2n*v+L*w),norm(v+2n*w)];}}}
 else if(method==="window"){const pre=[vol,x];for(let i=2;i<16;i++)pre.push(mul(pre[i-1],x));for(const h of E.toString(16)){for(let j=0;j<4;j++)vol=mul(vol,vol);const v=parseInt(h,16);if(v)vol=mul(vol,pre[v]);}}else throw Error("unsupported method");
 const u=vol[1],v=vol[3],nr=norm(u*u+L*u*v+K*v*v),det=norm(u*(u+L*v)-v*(-K*v));if(nr!==det)throw Error("period norm disagreement");
 return {base,ell:dText,gaussianOdd:String(a),gaussianEven:String(b2),eps:Number(eps),exponentBits:E.toString(2).length,odd:[String(u),String(v)],resultant:String(nr),gcd:String(gcd(nr,N)),nonzeroRootGcd:String(gcd(K,N)),denominatorGcd:String(gcd(16n-4n*L+K,N))};
}
module.exports={quarticPeriod};
