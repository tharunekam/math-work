// Exact integer and modular profile comparisons; no kernel claim.
function run() {
  const mod=(x,p)=>((x%p)+p)%p;
  let configurations=0,profiles=0,comparisons=0,thresholds=0,nonisotropic=0;
  const grid=Array.from({length:9},(_,i)=>[i%3-1,Math.floor(i/3)-1]);
  const assert=(x)=>{if(!x)throw new Error('profile mismatch')};
  function counts(ds) {const m=new Map();for(const d of ds)m.set(d,(m.get(d)||0)+1);return [...m.values()].sort((a,b)=>a-b)}
  for(let n=0;n<9**4;n++) {
    let a=n;const P=Array.from({length:4},()=>{const z=grid[a%9];a=Math.floor(a/9);return z});
    const edges=[];for(let i=0;i<4;i++)for(let j=0;j<4;j++)if(i!==j)edges.push((P[i][0]-P[j][0])**2+(P[i][1]-P[j][1])**2);
    configurations++;
    for(const p of [11,13,17,19]) {
      const Q=edges.map(d=>mod(d*4,p)); // scaling all coordinates by 2
      for(let i=0;i<edges.length;i++)for(let j=0;j<edges.length;j++){assert((edges[i]===edges[j])===(Q[i]===Q[j]));comparisons++}
      const F=counts(edges),G=counts(Q);assert(JSON.stringify(F)===JSON.stringify(G));
      for(let t=0;t<=edges.length;t++){assert(F.filter(c=>c<=t).length===G.filter(c=>c<=t).length);thresholds++}
      if(edges.every(d=>d!==0)){assert(Q.every(d=>d!==0));nonisotropic++}
      profiles++;
    }
  }
  return {configurations,profiles,comparisons,thresholds,nonisotropic,failures:0};
}
console.log(JSON.stringify(run()));
