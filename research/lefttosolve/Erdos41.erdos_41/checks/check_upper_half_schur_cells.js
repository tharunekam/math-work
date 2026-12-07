function run() {
  let allSets=0, upperHalfSets=0, activeSets=0, slackFits=0, deficitIdentities=0;
  const minima=[], sharpWitnesses=[];
  for (let r=1;r<=9;++r) {
    const low=Array(r+1).fill(Infinity), attained=[];
    for (let mask=0;mask<2**(2*r);++mask) {
      const S=Array.from({length:2*r},(_,i)=>i+1).filter(x=>mask&(1<<(x-1)));
      ++allSets;
      const e=S.length-r;
      if (e<0) continue;
      ++upperHalfSets;
      if(e>0)++activeSets;
      let n=0;
      for(const x of S)for(const y of S)
        if(x+y>r&&x+y<=2*r&&(mask&(1<<(x+y-1))))++n;
      for(let s=0;s<=2*r-S[S.length-1];++s) {
        ++slackFits;
        if (3*e*e+2*s*e>2*n+e)throw Error("vacant terminal support");
      }
      const U=S.slice(0,r), leaders=S.slice(r).reverse();
      let defect=0;
      const setU=new Set(U);
      for(const a of U)for(const b of U)if(a+b>r&&setU.has(a+b))++defect;
      for(let j=0;j<leaders.length;++j) {
        const c=leaders[j];defect+=2*r-j-c;
        for(let a=1;a<c;++a)if(!(mask&(1<<(a-1)))&&!(mask&(1<<(c-a-1))))++defect;
      }
      if(2*(n-defect)!==3*e*e-e)throw Error("exact hole and displacement decomposition");
      ++deficitIdentities;
      low[e]=Math.min(low[e],n);
    }
    for(let e=1;e<=r;++e) {
      const S=Array.from({length:2*r},(_,i)=>i+1).filter(a=>a<=r||a>2*r-e);
      let n=0;
      for(const x of S)for(const y of S)if(x+y>r&&S.includes(x+y))++n;
      if(n!==low[e]||2*n!==3*e*e-e)throw Error("sharpness");
      attained.push(n);
    }
    minima.push(low);sharpWitnesses.push(attained);
  }
  const parents=[
    [0,1,4,26,38,83,126,300,393,546,769,1007,1297,1566,3313,3722,5090,5665,7016],
    [0,6,14,23,47,68,120,252,324,540,941,1556,2027,2723,3128,3746,4860,5586,6582,7826],
    [0,3,8,26,43,107,161,267,568,601,1071,1464,1810,2646,3333,3767,4543,5415,6610,7722]
  ];
  let actualRows=0,cellRuns=0,orderedCellRecords=0,maxSignedFibre=0,attainedTwo=0;
  for(const A of parents) {
    const triple=new Set();
    for(let i=0;i<A.length;++i)for(let j=i;j<A.length;++j)for(let k=j;k<A.length;++k){
      const t=A[i]+A[j]+A[k];
      if(triple.has(t))throw Error("parent is not B3");
      triple.add(t);
    }
    ++actualRows;
    for(let T=1;T<=512;++T){
      const n=new Map(),seen=new Set(),vals=new Map();
      for(const a of A){const i=Math.floor(a/T);n.set(i,(n.get(i)||0)+1);}
      let total=0;
      for(const [i,m] of n)for(const [j,k] of n)if(i>0&&j>0)total+=m*k*(n.get(i+j)||0);
      for(const x of A)for(const y of A)for(const z of A){
        const i=Math.floor(x/T),j=Math.floor(y/T);
        if(!i||!j||i+j!==Math.floor(z/T))continue;
        const v=x+y+T-z,key=2*v+Number(x<=y);
        if(v<1||v>3*T-2||z===x||z===y||seen.has(key))throw Error("signed labelling");
        seen.add(key);vals.set(v,1+(vals.get(v)||0));
      }
      if(total!==seen.size||total>2*(3*T-2))throw Error("occupancy product budget");
      ++cellRuns;orderedCellRecords+=total;
      for(const count of vals.values()){maxSignedFibre=Math.max(maxSignedFibre,count);if(count===2)++attainedTwo;}
    }
  }
  return {allSets,upperHalfSets,activeSets,slackFits,deficitIdentities,minima,sharpWitnesses,actualRows,cellRuns,
    orderedCellRecords,maxSignedFibre,attainedTwo};
}

console.log(JSON.stringify(run(), null, 2));
