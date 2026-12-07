function checkCommonSections(nX,nY) {
  const masks=1<<nY, columns=1<<nX;
  const pop=m=>{let k=0;for(;m;m&=m-1)++k;return k;};
  const fall=(n,r)=>{let z=1;for(let i=0;i<r;i++) z*=n-i;return z;};
  let checks=0, equality=0, positive=0,greedyChecks=0;
  const encode=nY*nX, max=1<<encode;
  if(encode>22)throw Error("test space too large");
  for(let rel=0;rel<max;rel++){
    const N=Array.from({length:nX},(_,x)=>(rel>>>(nY*x))&(masks-1));
    for(let s=0;s<=nY;s++){
      const H=N.reduce((mask,nb,x)=>pop(nb)>=s?mask|(1<<x):mask,0);
      const colMasks=Array.from({length:nY},(_,y)=>N.reduce((mask,nb,x)=>nb&(1<<y)?mask|(1<<x):mask,0));
      let used=0,kept=H;
      for(let r=0;r<=s;r++){
        let best=-1;
        for(let T=0;T<masks;T++) if(pop(T)===r){
          const U=N.reduce((u,nb,x)=>((T&nb)===T && H&(1<<x))?u|(1<<x):u,0);
          best=Math.max(best,pop(U));
        }
        const left=pop(H)*fall(s,r), right=best*fall(nY,r);
        if(left>right)throw Error(JSON.stringify({rel,s,r,H,best}));
        ++checks;
        if(left===right)++equality;
        if(left>0)++positive;
        if(pop(used)!==r || pop(kept)*fall(nY,r)<left)throw Error("greedy invariant");
        ++greedyChecks;
        if(r===s)break;
        let next=-1,nextSize=-1;
        for(let y=0;y<nY;y++)if(!(used&(1<<y))){const z=pop(kept&colMasks[y]);if(z>nextSize){next=y;nextSize=z;}}
        if(next<0)throw Error("missing row");
        used|=1<<next;kept&=colMasks[next];
      }
    }
  }
  return {columns:nX,rows:nY,relations:max,claims_checked:checks,positive_bounds:positive,sharp_equalities:equality,greedy_invariants_checked:greedyChecks};
}

console.log(JSON.stringify(checkCommonSections(4,4),null,2));
