function side(p,b,mask,t){const n=p.length,m=b.length,sum=x=>x.reduce((a,v)=>a+v,0n),A=sum(p),out=(i,j)=>!!(mask&(1<<(i*m+j)));
 const U=p.map((_,i)=>sum(b.map((v,j)=>out(i,j)?v:0n))),R=U.map(v=>v<t?t-v:0n),E=U.map(v=>v>t?v-t:0n);
 const W=sum(p.map((v,i)=>v*U[i])),Z=sum(p.map((v,i)=>v*R[i])),T=sum(p.map((v,i)=>v*E[i])),D=sum(p.map((v,i)=>v*R[i]**2n)),V=A*sum(p.map((v,i)=>v*U[i]**2n))-W*W,Vr=A*D-Z*Z;
 const Gam=A*sum(p.map((v,i)=>v*R[i]*U[i]))-Z*W;if(Gam!==-Vr-Z*T)throw Error("mixed variance");
 let S=0n,S2=0n,C=0n,F=0n;for(let i=0;i<n;i++)for(let j=0;j<n;j++){const q=sum(b.map((v,k)=>out(i,k)!==out(j,k)?v:0n)),a=p[i]*p[j];S+=a*q;S2+=a*q*q;C+=a*U[i]*q;F+=a*R[i]*q;}
 return {A,W,V,Vr,Gam,S,S2,K:A*C-W*S,Kr:A*F-Z*S};}
function trans(a,b,m){let v=0;for(let i=0;i<a;i++)for(let j=0;j<b;j++)if(!(m&(1<<(i*b+j))))v|=1<<(j*a+i);return v;}
const result={graphs:0,slopeTests:0,strictDegreeCorrection:0};
for(const [a,b] of [[2,2],[2,3],[3,2],[3,3]])for(let s=0;s<5;s++){
 const p=Array.from({length:a},(_,i)=>BigInt(1+(s+2*i+i*s)%5)),q=Array.from({length:b},(_,i)=>BigInt(1+(2*s+3*i+i*s)%6));
 for(let m=0;m<1<<(a*b);m++)for(const t of [1n,3n,5n,7n,9n]){
  const x=side(p,q,m,t),y=side(q,p,trans(a,b,m),t),A=x.A,B=y.A,dn=A*B-2n*x.W,del=dn*(x.V-y.V);
  if(B*x.K+A*y.K!==del)throw Error("degree covariance identity");let base=A*A*B*B*(x.S2+y.S2)-B*B*x.S*x.S-A*A*y.S*y.S;
  if((x.V+y.V)*base<2n*del*del)throw Error("equal-pool optimal correction");
  for(const u of [-1n,0n,1n])for(const v of [-2n,0n,1n,2n]){const left=base-4n*A*B*(u*(B*x.Kr+A*y.Kr)+v*del)+2n*A*A*B*B*(u*u*(x.Vr+y.Vr)+v*v*(x.V+y.V)+2n*u*v*(x.Gam+y.Gam));
   if(left<0n)throw Error("mixed pooled degree regression");result.slopeTests++;}
  result.graphs++;result.strictDegreeCorrection+=Number(del!==0n);
 }}
console.log(JSON.stringify(result,null,2));
