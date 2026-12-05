"use strict";

// node query_fourier_restriction.js
// All counts and squared Walsh coefficients below are exact integers.
function testDimension(n) {
  const N=1<<n, masks=Array.from({length:N},(_,x)=>x);
  const w=masks.map(x=>{let k=0;while(x){x&=x-1;k++;}return k;});
  const chi=masks.map(a=>masks.map(x=>(w[a&x]&1)?-1:1));
  const subsets=masks.map(s=>masks.filter(t=>(t&s)===t));
  const bin=(a,k)=>{if(k<0||k>a)return 0;let s=1;for(let j=1;j<=k;j++)s=s*(a-j+1)/j;return s;};
  // For each fixed signing z, enumerate the full restricted truth table at z XOR x.
  const faces=masks.map(s=>subsets[N-1-s].map(z=>subsets[s].map(x=>z|x)));
  const choices=[];
  for(const H of masks)for(let m=0;m<=w[H];m++){
    const free=subsets[H].filter(s=>w[s]===m);
    for(let s=1;s<=m;s++)choices.push({H,m,s,free,
      weights:masks.map(a=>bin(w[a&H],s)),factor:bin(w[H]-s,m-s)});
  }
  let projectionChecks=0, momentChecks=0, trueBadFaces=0, signedFaces=0;
  for(let truth=0;truth<(1<<N);truth++){
    const f=masks.map(x=>(truth>>x)&1);
    const W=chi.map(row=>{let c=0;for(let x=0;x<N;x++)c+=f[x]*row[x];return c*c;});
    const tailCounts=masks.map(()=>new Int32Array(n+1));
    for(const S of masks){
      const m=w[S], local=new Int32Array(m+1), predicted=new Int32Array(m+1);
      for(const A of masks)predicted[w[A&S]]+=W[A];
      for(const xs of faces[S]){
        let degree=0;
        for(const B of subsets[S]){
          let coeff=0;
          for(const x of xs)coeff+=chi[B][x]*f[x];
          local[w[B]]+=coeff*coeff;
          if(coeff)degree=Math.max(degree,w[B]);
        }
        for(let s=1;s<=degree;s++)tailCounts[S][s]++;
        signedFaces++;
      }
      for(let r=0;r<=m;r++){
        // Both sides rescaled to 2^(2n), including normalization of the fixed signs.
        if(local[r]*(1<<(n-m))!==predicted[r])throw Error("Fourier projection identity");
        projectionChecks++;
      }
    }
    for(const {H,m,s,free,weights,factor} of choices){
      let bad=0,weighted=0;
      for(const S of free)bad+=tailCounts[S][s];
      for(const A of masks)weighted+=weights[A]*W[A];
      // Equivalent to Pr(real degree >= s) <= 4^m C(m,s) E[C(|A intersect H|,s)]/C(h,s).
      if(bad*(1<<(n-m))>factor*weighted)throw Error("residual degree bound");
      trueBadFaces+=bad;momentChecks++;
    }
  }
  return {variables:n,truth_tables:1<<N,all_pool_masks:N,
    signed_face_truth_tables:signedFaces,exact_degree_projection_checks:projectionChecks,
    pool_size_threshold_bounds:momentChecks,bad_faces_summed_over_pool_tests:trueBadFaces};
}

console.log(JSON.stringify([1,2,3,4].map(testDimension),null,2));
