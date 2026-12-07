"use strict";
function replay() {
  let state=712, templates=0, pairDeletions=0, singleBounds=0;
  const random=()=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state};
  for(let n=4;n<=23;n++) for(let t=0;t<18;t++){
    let score=0;
    const point=Array(n).fill(0), co=Array.from({length:n},()=>Array(n).fill(0));
    for(let a=0;a<n;a++)for(let b=0;b<a;b++)for(let c=0;c<b;c++){
      const x=Number(random()%3)-1;
      score+=x;for(const v of [a,b,c])point[v]+=x;
      for(const [i,j] of [[a,b],[a,c],[b,c]])co[i][j]=co[j][i]=co[i][j]+x;
    }
    const D=point.map(x=>score-x);
    const Q=co.map((v,i)=>v.map((q,j)=>score-point[i]-point[j]+q));
    const B=Math.max(...Q.flatMap((v,i)=>v.filter((_,j)=>j!==i)));
    const row=Q.map((v,i)=>v.reduce((s,f,j)=>s+(i===j?0:B-f),0));
    if(row.some((v,i)=>v!==(n-1)*B-(n-4)*D[i]))throw Error("row identity");
    const total=n*(n-1)*B-(n-3)*(n-4)*score;
    if(row.reduce((s,v)=>s+v,0)!==total)throw Error("total identity");
    if(D.some(v=>(n-3)*(n-4)*score-(n-1)*(n-2)*B>2*(n-4)*v))throw Error("inequality");
    templates++;pairDeletions+=n*(n-1)/2;singleBounds+=n;
  }
  return{rankRange:[4,23],seed:712,templates,pairDeletions,singleBounds,values:[-1,0,1]};
}
if(typeof module!=="undefined" && require.main===module) console.log(JSON.stringify(replay()));
