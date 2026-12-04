"use strict";
function check() {
  const counts={core_clipping_cases:0,conditional_step_residue_checks:0,conditional_step_moment_checks:0,clipped_refinement_checks:0};
  function require(x, msg){if(!x)throw Error(msg)}
  function mod(a,p){return ((a%p)+p)%p}
  function w(p,e,a){
    const q=BigInt(p);let v=0;
    while(v<e && a%q===0n){a/=q;v++}
    return v<e?(v%2===0?q+1n:0n):(e%2===0?q:1n)
  }
  function offsets(r,B,D){
    const s=[];
    for(const u of [1,4,16])for(const v of [1,4,16]){
      if(![1,2,5].includes(mod(r-u-v,8)))continue;
      for(let b=1;b<=B;b++)for(let d=1;d<=D;d++)
        s.push(BigInt(u)*9n**BigInt(b)+BigInt(v)*25n**BigInt(d));
    }return s
  }
  function step(s,G,F,p,e){
    const q=BigInt(p),N=p**e,Q=BigInt(N);
    const S=F.reduce((a,b)=>a+b,0n),maxF=F.reduce((a,b)=>a>b?a:b,0n);
    const occ=Array(p).fill(0);
    for(const t of s)occ[Number(t%q)]++;
    const collision=BigInt(Math.max(...occ));
    let sumZ=0n,sumD=0n,sumD2=0n,maxZ=0n;
    for(let a=0;a<N;a++){
      let Z=0n;
      for(let k=0;k<G.length;k++)Z+=F[k]*(q+1n-w(p,e,BigInt(a)-s[G[k]]));
      const D=S-Z;
      require(Z>=0n && Z<=(q+1n)*maxF*collision,"loss support cap");
      sumZ+=Z;sumD+=D;sumD2+=D*D;if(Z>maxZ)maxZ=Z;
      counts.conditional_step_residue_checks++;
    }
    require(sumZ===Q*S && sumD===0n,"conditional mean");
    require(sumD2<=Q*(maxZ*S-S*S),"conditional variance");
    counts.conditional_step_moment_checks++;
  }
  for(const r of [1,2,3,5,6,7])for(const [B,D] of [[4,5],[6,7]])for(const n0 of [0,37,109]){
    const n=BigInt(8*n0+r),s=offsets(r,B,D),K=s.length,core=[3,7,11];
    const costs=s.map(t=>core.reduce((v,p)=>v*( (n-t)%BigInt(p)===0n ? BigInt(p+1):1n),1n));
    const prod=costs.reduce((a,b)=>a*b,1n),G=[];
    for(let k=0;k<K;k++)if(costs[k]**BigInt(K)<=prod*prod)G.push(k);
    require(2*G.length>=K,"clipped subset has half the cells");
    counts.core_clipping_cases++;
    const C=s.map(t=>core.reduce((v,p)=>v*w(p,1,n-t),1n));
    const minC=G.map(k=>C[k]).reduce((a,b)=>a<b?a:b);
    step(s,G,G.map(()=>1n),19,2);
    step(s,G,G.map(k=>w(19,2,BigInt(n0)-s[k])),23,2);
    step(s,G,G.map(k=>w(19,2,BigInt(n0)-s[k])*w(23,2,BigInt(n0+9)-s[k])),7,3);
    for(let i=0;i<31;i++){
      const tail=s.map(t=>w(19,2,BigInt(i*i+n0)-t)*w(23,2,BigInt(13*i+7*n0)-t));
      const actual=tail.reduce((a,b,k)=>a+C[k]*b,0n);
      const clipped=minC*G.reduce((a,k)=>a+tail[k],0n);
      require(actual>=clipped,"clipped comparison");counts.clipped_refinement_checks++;
    }
  }
  return counts;
}
console.log(JSON.stringify(check(), null, 2));
