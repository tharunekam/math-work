// Exhaust the finite disjoint-prefix, sparse-neighborhood, and long-gap union bounds.
import assert from "node:assert/strict";
let b3Sets=0, comparisons=0, maxWindows=0, sawSharedMaximalGap=false;
function check(A){
  const sums=new Set();
  for(let i=0;i<A.length;i++)for(let j=i;j<A.length;j++)for(let k=j;k<A.length;k++){
    const s=A[i]+A[j]+A[k];if(sums.has(s))return;sums.add(s);
  }
  b3Sets++;
  const occupied=new Set(A);
  for(let H=1;H<=6;H++){
    const P=A.filter(a=>a<=H),Q=A.filter(a=>a>H);
    if(!P.length||!Q.length)continue;
    const centers=[];
    for(let i=0;i<Q.length;i++)for(let j=i;j<Q.length;j++)centers.push(Q[i]+Q[j]);
    centers.sort((a,b)=>a-b);
    for(let r=0;r<H;r++){
      const g=Math.floor(H/(r+1));
      const G=centers.filter(s=>A.filter(x=>Math.abs(x-s)<=H).length<=r);
      if(!G.length)continue;
      comparisons++;
      const U=new Set(), W=[];
      for(const s of G){
        const inside=[];let run=[];
        function endRun(){if(run.length>=g)for(const v of run){U.add(v);inside.push(v);}run=[];}
        for(let v=s-H;v<=s+H;v++){if(occupied.has(v))endRun();else run.push(v);}endRun();
        assert(inside.length>=H);
        if(!W.length||s-W.at(-1)>2*H)W.push(s);
      }
      assert((3*H+1)*U.size>=H*G.length*P.length);
      assert((5*H+1)*W.length>=G.length*P.length);
      maxWindows=Math.max(maxWindows,W.length);
      if(W.length>=2&&!A.some(v=>W[0]-H<=v&&v<=W.at(-1)+H))sawSharedMaximalGap=true;
    }
  }
}
function visit(A,next){
  if(A.length>=2)check(A);
  if(A.length===5)return;
  for(let a=next;a<=16;a++)visit(A.concat([a]),a+1);
}
visit([],0);
assert(sawSharedMaximalGap);
console.log(JSON.stringify({b3Sets,comparisons,maxWindows,sawSharedMaximalGap}));
