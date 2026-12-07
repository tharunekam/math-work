'use strict';
const U=10n**12n,W=10n**130n;
function floor(a,b){if(b<=0n)throw Error('denominator');return a>=0n?a/b:-((-a+b-1n)/b);}
function ceil(a,b){return -floor(-a,b);}
function isqrt(v){if(v<0n)throw Error('sqrt');if(v<2n)return v;let x=1n<<BigInt(Math.ceil(v.toString(2).length/2));for(;;){const y=(x+v/x)/2n;if(y>=x)return x;x=y;}}
function fixed(a,b=1n){return [floor(a*W,b),ceil(a*W,b)];}
function add(a,b){return [a[0]+b[0],a[1]+b[1]];}
function minus(a){return [-a[1],-a[0]];}
function mul(a,b){const p=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];let lo=p[0],hi=lo;for(const x of p){if(x<lo)lo=x;if(x>hi)hi=x;}return[floor(lo,W),ceil(hi,W)];}
function pow(a,k){let z=fixed(1n);while(k){if(k%2)z=mul(z,a);k>>=1;if(k)a=mul(a,a);}return z;}
function square(a){const h=a[0]**2n>a[1]**2n?a[0]**2n:a[1]**2n,l=a[0]*a[1]<=0n?0n:(a[0]**2n<a[1]**2n?a[0]**2n:a[1]**2n);return[floor(l,W),ceil(h,W)];}
function bin(n,k){let z=1n;for(let j=1;j<=k;j++)z=z*BigInt(n-j+1)/BigInt(j);return z;}
function certify(n,f,scale,u,w){
 const N=BigInt(n),den=N*N*U*U,one=fixed(1n);if((!Number.isInteger(n)||n<30||n>45)||f[0]!==0||new Set(f).size!==n||!f.every((a,i)=>Number.isSafeInteger(a)&&a>=0&&a<n)||!scale.every((x,i)=>x>=U&&x===scale[n-1-i]))throw Error('expected order in 30..45');
 const T=scale.map((x,i)=>scale.map((y,j)=>x*y*BigInt(f[Math.abs(i-j)]))),rs=T.map(r=>r.reduce((s,v)=>s+v,0n));
 for(const x of rs)if((x-den)**2n*(500000000000n**2n)>den*den)throw Error('row scale error exceeds 2e-12');
 for(let i=0;i<n;i++)for(let j=0;j<n;j++){let ov=0n;for(let k=0;k<n;k++)ov+=T[i][k]<T[j][k]?T[i][k]:T[j][k];if(ov*10n*500000000000n<=3n*den*500000000001n)throw Error('normalized overlap below .3');}
 const es=ceil(2n*W,10n**11n); // true centered B differs from J-T/den by <=2e-11 in operator norm.
 let s2=0n;for(const row of T)for(const e of row)s2+=e*e;
 const fhi=ceil(s2*(10n**11n+2n)**2n*W,den*den*10n**22n)-W;
 function trial(z,parity){if(z.reduce((s,x)=>s+x,0n)!==0n||!z.every((x,i)=>x===BigInt(parity)*z[n-1-i]))throw Error('vector parity or center');
  const z2=z.reduce((s,x)=>s+x*x,0n);if((z2-U*U)**2n*10n**20n>U**4n)throw Error('unit vector proposal');
  const b=T.map(row=>-row.reduce((s,x,j)=>s+x*z[j],0n)),m=b.reduce((s,x,i)=>s+x*z[i],0n),q=fixed(m,den*z2);let err=0n;for(let i=0;i<n;i++)err+=(b[i]*z2-m*z[i])**2n;
  const residual=isqrt(ceil(err*W*W,den*den*z2**3n))+1n+2n*es;return {z,q:[q[0]-es,q[1]+es],residual};}
 const A=trial(u,-1),B=trial(w,1),rem=fhi-floor(A.q[0]**2n,W)-floor(B.q[0]**2n,W);if(A.q[0]<=0n||B.q[0]<=0n||rem<0n)throw Error('eigen isolation');const other=isqrt(rem*W)+1n;
 function axis(x){const gap=x.q[0]-other;if(gap<=0n)throw Error('not isolated');const high=x.q[1]+ceil(x.residual*x.residual,gap),tol=ceil(2n*x.residual*W,gap)+ceil(2n*W,10n**10n);const coords=x.z.map(z=>{const t=fixed(z,U);return [t[0]-tol,t[1]+tol];});return {value:[x.q[0],high],tol,coords};}
 const a=axis(A),b=axis(B),max=n,poly=Array.from({length:n+1},()=>Array.from({length:n+1},()=>[0n,0n]));poly[0][0]=one;
 for(let i=0;i<Math.floor(n/2);i++){const v=a.coords[i],w=b.coords[i],w2=mul(fixed(2n),w),ww=square(w),vv=minus(square(v));for(let k=2*i+2;k>0;k--)for(let t=0;t<=k;t++){const d=k-t;let v=poly[d][t];if(t)v=add(v,mul(w2,poly[d][t-1]));if(t>1)v=add(v,mul(ww,poly[d][t-2]));if(d>1)v=add(v,mul(vv,poly[d-2][t]));poly[d][t]=v;}}
 if(n%2){const wc=b.coords[n>>1];for(let k=n;k>0;k--)for(let t=1;t<=k;t++)poly[k-t][t]=add(poly[k-t][t],mul(wc,poly[k-t][t-1]));}
 const values=[];let sum=[0n,0n];for(let k=0;k<=n;k++){let z=[0n,0n];for(let t=0;t<=k;t++){if((k-t)%2)continue;const p=square(poly[k-t][t]);const term=mul(mul(mul(p,pow(a.value,k-t)),pow(b.value,t)),fixed(N**BigInt(k),bin(n,k)*bin(k,t)));z=add(z,term);}values.push(z);sum=add(sum,k%2?minus(z):z);}
 const out=x=>x.map((y,i)=>Number((i?ceil:floor)(y*10n**12n,W)));return {n,scaleResidualCap:'2e-12',centeredMatrixOperatorError:'2e-11',odd:out(a.value),even:out(b.value),axisCoordinateError:[Number(ceil(a.tol*10n**12n,W)),Number(ceil(b.tol*10n**12n,W))],otherOp:Number(ceil(other*10n**12n,W)),twoModeCore:out(sum),degrees:values.map(out)};
}module.exports={certify};