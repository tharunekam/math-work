'use strict';
const U=1000000000000n;
function sqrtCeil(x){if(x<0n)throw Error('negative radicand');if(!x)return 0n;let a=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){const b=(a+x/a)/2n;if(b>=a)return a*a===x?a:a+1n;a=b;}}
function vectors(natural) {
 const a=natural, n=a.length, make=(odd)=>{let v=Array.from({length:n},(_,i)=>odd?i-(n-1)/2:((i-(n-1)/2)**2)),mat=a.map((x,i)=>a.map((y,j)=>x*y*Math.abs(i-j)/(n*n)));for(let it=0;it<55;it++){const w=v.map((_,i)=>-v.reduce((z,t,j)=>z+t*mat[i][j],0)),mean=w.reduce((x,t)=>x+t,0)/n;const p=w.map((x,i)=>odd?(x-w[n-1-i])/2:(x+w[n-1-i])/2-mean),norm=Math.sqrt(p.reduce((z,t)=>z+t*t,0));v=p.map(x=>x/norm);}
 let z=v.map(x=>BigInt(Math.round(x*1000000)));if(!odd){const s=z.reduce((x,t)=>x+t,0n);z=z.map(x=>BigInt(n)*x-s);}if(z.some((v,i)=>v!==(odd?-z[n-1-i]:z[n-1-i]))||z.reduce((s,x)=>s+x,0n)!==0n)throw Error('trial-vector parity');return z;
 };return [make(true),make(false)];
}
function trial(perm,scales,Fhi,tv){
 const n=perm.length,ord=BigInt(n),D=U*U*ord*ord,c=scales.map(BigInt),f=perm.map(BigInt),floor=(a,b)=>a<0n?-((-a+b-1n)/b):a/b,ceil=(a,b)=>-floor(-a,b),safe=x=>{const y=Number(x);if(!Number.isSafeInteger(y)||BigInt(y)!==x)throw Error('trial bound precision');return y;};
 let odd=null,evenLower=0n;for(let h=0;h<2;h++){const v=tv[h],x=v.map((q,j)=>q*c[j]),Q=v.reduce((s,x)=>s+x*x,0n);let z=0n,ss=0n;for(let i=0;2*i<n;i++){let s=0n;for(let j=0;j<n;j++)s-=x[j]*f[Math.abs(i-j)];s*=c[i];const multi=2*i===n-1?1n:2n;z+=multi*s*v[i];ss+=multi*s*s;}
 const den=Q*D,lo=floor(z*U,den)-21000n,hi=ceil(z*U,den)+21000n;if(h){evenLower=lo>0n?lo:hi<0n?-hi:0n;continue;}
 const rem=Q*ss-z*z;if(rem<0n)throw Error('bad Rayleigh residual');const eps=sqrtCeil(ceil(rem*U**2n,den**2n))+42000n,rest=sqrtCeil(BigInt(Fhi)*U-lo*lo);if(lo<=rest)throw Error('uncertified spectral separation');odd=[lo,hi+ceil(eps*eps,lo-rest),rest,eps];
 }return [...odd,evenLower].map(safe);
}
module.exports={vectors,trial};