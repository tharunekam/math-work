// Finite regression checks for FlatCloudVariance.md. Node.js, no packages.
// Exact counts and scaled Cauchy-Schwarz checks use safe integers; numerical checks are not proofs of the Fourier inequalities.
function verify(){
 const assert=(b,m)=>{if(!b)throw Error(m)};
 function field(p){
  const M=p**3-1,mod=x=>((x%p)+p)%p;let c0,c1,c2,ok=false;
  outer:for(c2=0;c2<p;c2++)for(c1=0;c1<p;c1++)for(c0=1;c0<p;c0++){if(!Array.from({length:p},(_,x)=>x).some(x=>mod(x*x*x+c2*x*x+c1*x+c0)===0)){ok=true;break outer}}
  assert(ok,"irreducible cubic");
  const dec=a=>[a%p,Math.floor(a/p)%p,Math.floor(a/(p*p))],enc=a=>a[0]+p*a[1]+p*p*a[2];
  function mul(a,b){const A=dec(a),B=dec(b),C=[0,0,0,0,0];for(let i=0;i<3;i++)for(let j=0;j<3;j++)C[i+j]+=A[i]*B[j];for(let k=4;k>=3;k--){const t=mod(C[k]);C[k-3]-=t*c0;C[k-2]-=t*c1;C[k-1]-=t*c2}return enc(C.slice(0,3).map(mod))}
  function pow(a,n){let r=1;while(n){if(n%2)r=mul(r,a);a=mul(a,a);n=Math.floor(n/2)}return r}
  let n=M;const factors=[];for(let d=2;d*d<=n;d++)if(n%d===0){factors.push(d);while(n%d===0)n/=d}if(n>1)factors.push(n);
  let g=2;while(g<=M&&factors.some(d=>pow(g,M/d)===1))g++;assert(g<=M,"primitive");
  const log=new Int32Array(M+1).fill(-1);let x=1;for(let j=0;j<M;j++){assert(log[x]<0,"cycle");log[x]=j;x=mul(x,g)}assert(x===1,"cycle length");
  return {M,B:Array.from({length:p},(_,a)=>log[p+a])}
 }
 let windows=0,exactChecks=0,numericalChecks=0,clouds=0;
 for(const q of [3,5,7,11,13,17,19,23,29,31]){
  const {M,B:original}=field(q),C=2,L=1+Math.log(M);
  for(const shift of [0,Math.floor(M/7),Math.floor(M/2)]){
   const B=original.map(x=>(x+shift)%M), J=B.filter(b=>8*b>=3*M&&8*b<=5*M);
   for(const H of [...new Set([1,Math.floor(M/1000),Math.floor(M/200),Math.floor(M/64)])]){
    if(H<1||H>M/32)continue;
    const step=Math.max(1,Math.floor(M/512));
    for(let x=2*H+1;x<=Math.floor(M/16);x+=step){
     const h=2*H+1,mu=q*h/M;
     const N=B.map(b=>B.filter(d=>Math.abs((d-b+M)%M-x)<=H).length);
     const R=B.map(d=>B.filter(b=>Math.abs((d-b+M)%M-x)<=H).length);
     const vn=N.reduce((s,n)=>s+(M*n-q*h)**2,0),vr=R.reduce((s,n)=>s+(M*n-q*h)**2,0);
     assert(Number.isSafeInteger(vn)&&Number.isSafeInteger(vr),"integer precision");
     const bound=C*C*q*q*h/M+C**3*q**1.5*L*L;
     assert(vn/M**2<=bound+1e-8&&vr/M**2<=bound+1e-8,"variance estimate");numericalChecks+=2;
     const P=J.reduce((s,b)=>s+N[B.indexOf(b)],0);
     let direct=0;for(const b of J)for(const d of B)if(Math.abs(d-b-x)<=H){assert(4*d>=M&&4*d<=3*M,"no wrap central");direct++}
     assert(P===direct,"exact/cyclic pair count");exactChecks++;
     const err=C*q**1.5*h*L/M+C*C*q*(1+L)*L;
     assert(Math.abs(P-J.length*mu)<=err+1e-8,"restricted convolution estimate");numericalChecks++;
     for(const t of [...new Set([0,1,Math.floor(q/4),Math.floor(q/2),q])]){
      if(t>q)continue;
      // Worst deletion for the sum of both endpoint degrees, hence not a random-deletion assumption.
      const D=B.map((b,i)=>({b,i,score:N[i]+R[i]})).sort((a,b)=>b.score-a.score).slice(0,t);
      const dn=D.reduce((s,d)=>s+N[d.i],0),dr=D.reduce((s,d)=>s+R[d.i],0);
      for(const [u,v] of [[dn,vn],[dr,vr]]){const scaled=M*u-t*q*h;assert(Number.isSafeInteger(scaled**2)&&Number.isSafeInteger(t*v),"scaled precision");assert(scaled**2<=t*v,"exact CS");exactChecks++}
      const deleted=new Set(D.map(d=>d.b));let surviving=0;
      for(const b of J)for(const d of B)if(!deleted.has(b)&&!deleted.has(d)&&Math.abs(d-b-x)<=H)surviving++;
      assert(P-surviving<=dn+dr,"exact endpoint union bound");exactChecks++;
      assert(surviving+1e-8>=(J.length-2*t)*mu-err-2*Math.sqrt(t*bound),"variance deletion inequality");numericalChecks++;
     }
     windows++;
    }
   }
   clouds++;
  }
 }
 return {clouds,windows,exactChecks,numericalChecks};
}
console.log(JSON.stringify(verify(),null,2));
