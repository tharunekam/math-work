'use strict';
const U=10n**12n,A=10n**9n,H=1000001n,D=1000000n;
const floor=(x,y)=>x<0n?-((-x+y-1n)/y):x/y;
const ceil=(x,y)=>-floor(-x,y);
function product(x,y) {
 const v=[x[0]*y[0],x[0]*y[1],x[1]*y[0],x[1]*y[1]];
 let a=v[0],b=v[0];for(const e of v){if(e<a)a=e;if(e>b)b=e;}
 return [floor(a,U),ceil(b,U)];
}
function certify(n) {
 const N=BigInt(n),I=Array.from({length:n},(_,j)=>j);
 let a=I.map(()=>2);for(let t=0;t<76;t++)a=a.map((v,i)=>Math.sqrt(n*n*v/a.reduce((s,b,j)=>s+Math.abs(j-i)*b,0)));
 const v=a.map((a0,i)=>BigInt(Math.round((a0+a[n-i-1])*5e8)));
 const den=A*A*N*N,M=I.map(i=>I.map(j=>v[i]*v[j]*BigInt(Math.abs(i-j))));
 const eps=100000000n,rr=eps+1n,ss=eps-1n;
 let lam=8n*ss-7n*rr;
 if(lam<=0n||rr*eps*D*D>lam*ss*H*H||rr*rr*D*D>lam*eps*H*H)throw Error('scale ratio');
 for(let i=0;i<n;i++){
  const s=M[i].reduce((a,b)=>a+b,0n),e=s>den?s-den:den-s;if(e*eps>den)throw Error('scale residual');
  for(let j=0;j<=i;j++){let c=0n;for(let k=0;k<n;k++)c+=M[i][k]<M[j][k]?M[i][k]:M[j][k];if(8n*eps*c<den*rr)throw Error('scale overlap');}
 }
 const f=I.map(i=>I.map(j=>[floor(U*v[i]*v[j]*D*D,A*A*H*H),ceil(U*v[i]*v[j]*H*H,A*A*D*D)]));
 const X=I.map(i=>I.map(j=>{const d=BigInt(Math.abs(i-j));return [floor(N*U-d*f[i][j][1],N*N),ceil(N*U-d*f[i][j][0],N*N)];}));
 let peak=0n,dpeak=0;
 for(let d=1;d<n-1;d++){
  const K=I.map(i=>I.map(j=>{let lo=0n,hi=0n;for(const [k,sign] of [[j-d,1],[j+d,1],[j-d-1,-1],[j+d+1,-1]]){
   if(k<0||k>=n)continue;const p=product(X[i][k],f[k][j]);if(sign===1){lo+=p[0];hi+=p[1];}else{lo-=p[1];hi-=p[0];}}
   return [lo,hi];}));
  let t=0n;for(let i=0;i<n;i++)for(let j=0;j<=i;j++)t+=(i===j?1n:2n)*product(K[i][j],K[j][i])[1];
  if(t>peak){peak=t;dpeak=d;}
 }
 return {n,unit:U.toString(),maxSquared:peak.toString(),maxLag:dpeak};
}
const rows=[];for(let n=51;n<=69;n++)rows.push(certify(n));console.log(JSON.stringify(rows));