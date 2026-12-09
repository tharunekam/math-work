'use strict';
const {numberField}=require('./number-field.js'),{splitQuad}=require('./quadratic-subfield.js');
const abs=a=>a<0n?-a:a,gcd=(a,b)=>b?gcd(b,a%b):abs(a),lcm=(a,b)=>a/gcd(a,b)*b;
const R=(a,b=1n)=>{if(!b)throw Error('zero scalar');const g=gcd(a,b)*(b<0n?-1n:1n);return [a/g,b/g];};
function joined(h,e){
 const s=splitQuad(h,e);if(s.unresolved)throw Error('unresolved quadratic subfield');const d=h.length-1,K=numberField(h),E=K.F(e);
 if(s.root){const w=s.root.map((z,i)=>{const [a,b]=z.split('/').map(BigInt);return ((i?0n:BigInt(e)*b)-a)+'/'+b;});return [s.root,w].map(q=>({p:h,t:[0,1],w:q}));}
 function solve(vs,targets){
  const n=vs.length,C=[...vs,...targets],Q=C.reduce((d,[x,y])=>lcm(lcm(d,x.b),y.b),1n);
  const A=Array.from({length:n},(_,i)=>C.map(v=>{const c=v[Math.floor(i/d)];return c.a[i%d]*(Q/c.b);}));
  let prev=1n;
  for(let i=0;i<n;i++){
   let j=i;while(j<n&&!A[j][i])j++;if(j===n)return null;[A[i],A[j]]=[A[j],A[i]];
   const l=A[i][i];for(let r=i+1;r<n;r++){const b=A[r][i];for(let k=i+1;k<C.length;k++){const z=l*A[r][k]-b*A[i][k];if(z%prev)throw Error('Bareiss division');A[r][k]=z/prev;}A[r][i]=0n;}prev=l;
  }
  return targets.map((v,k)=>{const a=Array(n);for(let i=n-1;i>=0;i--){let [b,q]=R(A[i][n+k]);for(let j=i+1;j<n;j++){const [t,z]=a[j];[b,q]=R(b*z-q*A[i][j]*t,q*z);}a[i]=R(b,q*A[i][i]);}return a;});
 }
 for(let l=1;l<=2*d+2;l++){
  const S=K.F(l),v=[[K.O,K.Z]];let last=v[0];for(let i=1;i<=2*d;i++){
   const [a,b]=last;last=[K.sub(K.mul(K.T,a),K.mul(S,b)),K.add(K.mul(K.T,b),K.mul(S,K.add(a,K.mul(E,b))))];if(i<2*d)v.push(last);
  }
  const z=solve(v,[last,[K.T,K.Z],[K.Z,K.O]]);if(!z)continue;
  const [relation,t,w]=z,n=relation.reduce((d,[a,b])=>lcm(d,b),1n),p=[...relation.map(([a,b])=>String(-a*(n/b))),String(n)];
  const strings=a=>a.map(([v,q])=>v+'/'+q),B=numberField(p),lift=a=>a.reduceRight((v,[s,i])=>B.add(B.mul(v,B.T),B.fromCoefficients([s],i)),B.Z),u=lift(t),q=lift(w);
  const evalh=h.reduceRight((v,c)=>B.add(B.mul(v,u),B.F(c)),B.Z);
  if(!B.zero(evalh)||!B.zero(B.add(B.sub(B.mul(q,q),B.mul(B.F(e),q)),B.O))||!B.zero(B.sub(B.T,B.add(u,B.mul(B.F(l),q)))))throw Error('primitive field identity');
  return [{p,t:strings(t),w:strings(w),irreducible:s.irreducible,lambda:l}];
 }
 throw Error('failed separating coordinate');
}
module.exports={joined};
