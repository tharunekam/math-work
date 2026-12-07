import assert from 'node:assert/strict';
let rotations=0,starts=0,edges=0,profiles=0;
function sum(a){return a.reduce((s,t)=>s+t,0);}
for(let k=2;k<=24;k++){
  const n=3*k-1;
  for(let d=0;d<n;d++){
    const overlap=Math.max(0,k-d,k-(n-d));
    let hit=0;
    for(let s=0;s<n;s++){
      const col=x=>Math.min(2,Math.floor(((x-s+n)%n)/k));
      if(col(0)===col(d))hit++;
    }
    assert(hit<=3*overlap);rotations+=n;starts++;
  }
  for(let h=0;h<7;h++){
    // Physical weighted Andrasfai graphs, not just permitted distances.
    const w=Array.from({length:n},(_,i)=>1+(i*(h+1)+h*h)%9),W=sum(w),seenStart=[],D=[];
    const adjacent=(u,v)=>{const z=(u-v+n)%n;return z>=k&&z<2*k;};
    for(let i=0;i<n;i++){
      const marks=Array.from({length:n},(_,v)=>v).filter(v=>adjacent(i,v));
      const p=Array.from({length:n},(_,v)=>v).find(a=>marks.every(q=>(q-a+n)%n<k));
      assert(Number.isInteger(p));seenStart.push(p);D.push(sum(marks.map(v=>w[v])));
    }
    assert(sum(D)>=0);let cover=0,mono=0;
    const deficit=Math.max(0,W-3*Math.min(...D)); // 3W gamma
    for(let s=0;s<n;s++){
      const c=seenStart.map(x=>Math.min(2,Math.floor(((x-s+n)%n)/k)));
      const M=[0,0,0];for(let i=0;i<n;i++)M[c[i]]+=w[i];
      const imbalance=sum(M.map(x=>Math.max(0,W-3*x)));
      const at=sum(w.filter((_,i)=>seenStart[i]===s));
      assert(imbalance<=3*deficit+3*at);
      cover+=imbalance;
      for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(adjacent(i,j)){
        if(c[i]===c[j])mono+=w[i]*w[j];edges++;
      }
    }
    assert(mono===0);assert(cover<=3*n*deficit+3*W);
    profiles++;
  }
}
console.log(JSON.stringify({indices:23,orderedSeparations:starts,rotationChecks:rotations,physicalProfiles:profiles,physicalEdgeRotationChecks:edges}));
