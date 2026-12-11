// Exact independent regression for odd_square_rank_growth.md.
// Number arithmetic only on bounded small integer graph controls;
// BigInt for squared rational projection checks and large parameters.
"use strict";
function audit() {
  const out={genuine_graphs:0,rectangular_controls:0,symmetric_overlap_controls:0,
    repeated_overlap_controls:0,cutoff_checks:0,positive_light_defect_checks:0,
    polarity_perturbations:0,projection_checks:0,negative_old_trace_controls:0,
    negative_light_trace_controls:0,heavy_trace_controls:0,threshold_checks:0};
  function ok(x,label){if(!x)throw Error(label);}
  const range=n=>Array.from({length:n},(_,i)=>i);
  const sum=a=>a.reduce((s,x)=>s+x,0);
  const dot=(a,b)=>sum(a.map((x,i)=>x*b[i]));
  const sq=x=>BigInt(x)*BigInt(x);
  for(let n=3;n<=6;n++){
    const vs=range(n), pairs=[];
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)pairs.push([i,j]);
    for(let mask=0;mask<2**pairs.length;mask++){
      const A=vs.map(()=>vs.map(()=>0));
      pairs.forEach(([i,j],p)=>{if(mask>>p&1)A[i][j]=A[j][i]=1;});
      const L=vs.map(i=>vs.map(j=>i!==j&&dot(A[i],A[j])===0?1:0));
      if(pairs.some(([i,j])=>dot(A[i],A[j])>1))continue;
      out.genuine_graphs++;
      for(let part=1;part<(1<<n)-1;part++){
        const M=vs.filter(i=>part>>i&1), C=vs.filter(i=>!(part>>i&1));
        if(M.length<2)continue;
        const S=M.map(i=>C.map(c=>A[i][c])), R=M.map(i=>C.map(c=>L[i][c]));
        if(C.some((_,c)=>sum(R.map(row=>row[c]))!==2||sum(S.map(row=>row[c]))>2))continue;
        out.rectangular_controls++;
        const cv=range(C.length), mv=range(M.length);
        const E=cv.map(c=>cv.map(d=>sum(R.map(row=>row[c]*row[d]))-2*(c===d?1:0)-L[C[c]][C[d]]));
        const Z=cv.filter(c=>E[c].some(v=>v!==0));
        const z=R.map(row=>sum(Z.map(c=>row[c])));
        const K=S.map(row=>R.map(r=>dot(row,r)));
        const g=S.map(row=>sum(cv.map(c=>sum(cv.map(d=>row[c]*E[c][d]*row[d])))));
        ok(sum(z)===2*Z.length,"label mass");
        let repeated=false;
        for(const i of mv){
          ok(g[i]===sum(K[i].map(k=>k*(k-1))),"overlap diagonal");
          for(const b of mv)if(K[i][b]>=2){
            repeated=true;
            ok(cv.every(c=>!S[i][c]||!R[b][c]||Z.includes(c)),"repeated overlap support");
            ok(K[i][b]<=z[b],"label column cap");
          }
        }
        if(!mv.every(i=>mv.every(b=>K[i][b]===K[b][i])))continue;
        out.symmetric_overlap_controls++;
        if(repeated)out.repeated_overlap_controls++;
        for(let T=1;T<=Math.max(2,Z.length+1);T++){
          const light=mv.filter(i=>z[i]<=T), heavy=mv.filter(i=>z[i]>T);
          const gLight=sum(light.map(i=>g[i]));
          const repeatMass=sum(light.map(i=>sum(K[i].map(k=>k>=2?k:0))));
          ok(heavy.length*T<=2*Z.length,"heavy count");
          ok(light.every(i=>K[i].every(k=>k<2||k<=T)),"symmetric overlap cutoff");
          ok(repeatMass<=4*Z.length,"repeated overlap mass");
          ok(gLight<=(T-1)*repeatMass,"weighted cutoff");
          ok(gLight<=4*(T-1)*Z.length,"light defect mass");
          out.cutoff_checks++;
          if(gLight>0)out.positive_light_defect_checks++;
        }
      }
    }
  }
  // For a prime q, take an exact symmetric projective polarity B0.
  // Signed perturbation B=B0+alpha*u*u^T preserves the constant row sum.
  // With v=B0*u and u perpendicular to constants, the defect image is
  // exactly span(u,v) (rank two) for alpha!=0 and nonsquare q.
  for(const q of [2,3,5,7,11]){
    const Pts=[];
    for(let a=0;a<q;a++)for(let b=0;b<q;b++)Pts.push([1,a,b]);
    for(let b=0;b<q;b++)Pts.push([0,1,b]);
    Pts.push([0,0,1]);
    const N=Pts.length, I=range(N);
    const B0=Pts.map(p=>Pts.map(t=>dot(p,t)%q===0?1:0));
    ok(B0.every(row=>sum(row)===q+1),"plane row sum");
    for(const i of I)for(const j of I)
      ok(dot(B0[i],B0[j])===q*(i===j?1:0)+1,"plane square");
    for(let seed=0;seed<6;seed++){
      const u=I.map(()=>0);
      u[seed%N]=1; u[(seed*5+1)%N]-=1;
      if(!u.some(x=>x!==0))continue;
      const v=B0.map(row=>dot(row,u)), m=dot(u,u), c=dot(u,v), det=q*m*m-c*c;
      ok(det>0,"projection rank");
      for(const alpha of [-3,-1,1,2]){
        const B=I.map(i=>I.map(j=>B0[i][j]+alpha*u[i]*u[j]));
        const P=I.map(i=>I.map(j=>q*m*u[i]*u[j]-c*(u[i]*v[j]+v[i]*u[j])+m*v[i]*v[j]));
        const Bu=I.map(i=>v[i]+alpha*m*u[i]), Bv=I.map(i=>(q+alpha*c)*u[i]);
        const BP=I.map(i=>I.map(j=>q*m*Bu[i]*u[j]-c*(Bu[i]*v[j]+Bv[i]*u[j])+m*Bv[i]*v[j]));
        ok(B.every(row=>sum(row)===q+1),"perturbed row sum");
        ok(sum(I.map(i=>P[i][i]))===2*det,"projection trace");
        ok(sum(P.map(row=>dot(row,row)))===2*det*det,"projection Frobenius");
        ok(I.every(i=>I.every(j=>BP[i][j]===BP[j][i])),"commutation");
        ok(sum(I.map(i=>BP[i][i]))===det*(sum(I.map(i=>B[i][i]))-q-1),"exceptional trace");
        const U=I.filter(i=>u[i]!==0||v[i]!==0);
        ok(I.filter(i=>!U.includes(i)).every(i=>P[i].every(x=>x===0)),"support");
        out.polarity_perturbations++;
        for(let trial=0;trial<7;trial++){
          const O=U.filter((i,j)=>(j+trial)%3===0);
          const L=U.filter((i,j)=>(j+trial)%3===1);
          const H=U.filter((i,j)=>(j+trial)%3===2);
          const tr=V=>sum(V.map(i=>BP[i][i]));
          const o=tr(O), l=tr(L), h=tr(H);
          ok(o+l+h===sum(I.map(i=>BP[i][i])),"trace partition");
          const BO=O.map(i=>U.map(j=>B[i][j]));
          const bound=Math.max(0,...BO.map(row=>sum(BO.map(other=>Math.abs(dot(row,other))))));
          const lightF=sum(L.map(i=>sum(U.map(j=>B[i][j]*B[i][j]))));
          ok(sq(o)<=4n*sq(det)*BigInt(bound),"old operator trace");
          ok(sq(l)<=2n*sq(det)*BigInt(lightF),"light Frobenius trace");
          const comp=det*sum(H.map(i=>B[i][i]))-h;
          const cent=BigInt(N)*BigInt(comp)-BigInt(H.length*(q+1)*det);
          ok(cent*cent<=BigInt(q)*sq(H.length)*sq(N)*sq(det),"heavy complement trace");
          out.projection_checks++;
          if(o<0)out.negative_old_trace_controls++;
          if(l<0)out.negative_light_trace_controls++;
          if(H.length>0&&comp!==0)out.heavy_trace_controls++;
        }
      }
    }
  }
  // Exact sixth-root and ceiling inequalities, with no floating powers.
  function ceilCube(n){let a=0n,b=1n;while(b*b*b<n)b*=2n;while(b-a>1n){const m=(a+b)/2n;if(m*m*m>=n)b=m;else a=m;}return b;}
  for(let i=1n;i<=2000n;i++){
    const D=(12n*i)**6n+2n*i+1n, r=i, T=ceilCube(D*D);
    ok((T-1n)**3n<D*D&&D*D<=T**3n,"ceil cutoff");
    ok(T**3n<=8n*D*D,"upper cutoff");
    ok((12n*r)**6n<=D,"small rank");
    ok((2n*r+3n)**3n<=729n*D*D,"old coefficient");
    const s=2n*r*D;
    ok(2n*s+2n*(D+1n)+4n*(T-1n)*s<=8n*r*D*T,"light budget");
    ok((D+1n)**2n<2n*(D*D+D+1n),"constant mass");
    ok(D>12n,"final contradiction");
    out.threshold_checks++;
  }
  ok(out.repeated_overlap_controls>0&&out.positive_light_defect_checks>0,"positive overlap coverage");
  ok(out.negative_old_trace_controls>0&&out.negative_light_trace_controls>0,"negative trace coverage");
  return out;
}
if(typeof module!=="undefined")console.log(JSON.stringify(audit(),null,2));
