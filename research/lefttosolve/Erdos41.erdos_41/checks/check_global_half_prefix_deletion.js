function run(){
  const rigorous=[];
  let words=0, thresholdTests=0, subsetAlternatives=0, optimumCost=0;
  function optimal(weights){
    const kept=[], erased=[];
    let loss=0;
    for(let i=0;i<weights.length;i+=2){
      kept.push(i,i+1);let pick=0;
      for(let j=1;j<kept.length;++j)if(weights[kept[j]]<weights[kept[pick]])pick=j;
      const [cut]=kept.splice(pick,1);erased.push(cut);loss+=weights[cut];
      let layered=0;
      for(let k=1;k<=Math.max(...weights);++k){
        let sum=0,def=0;
        for(let a=0;a<=i;a+=2){
          sum+=Number(weights[a]>=k)+Number(weights[a+1]>=k);
          def=Math.max(def,sum-(a+2)/2);
        }
        if(erased.filter(j=>weights[j]>=k).length!==def)throw Error("minimax threshold");
        layered+=def;++thresholdTests;
      }
      if(loss!==layered)throw Error("weighted optimum");
    }
    for(let j=1;j<=weights.length/2;++j)if(kept.filter(i=>i<2*j).length>j)throw Error("prefix capacity");
    return {kept,erased,loss};
  }
  for(let code=0;code<3**8;++code){
    const a=Array.from({length:8},(_,i)=>Math.floor(code/3**i)%3),ans=optimal(a);
    let best=Infinity;
    for(let bits=0;bits<256;++bits){
      let k=0,cost=0,legal=true;
      for(let i=0;i<8;++i){
        if(bits&(1<<i))++k;else cost+=a[i];
        if(i%2===1&&2*k>i+1)legal=false;
      }
      if(legal){++subsetAlternatives;best=Math.min(best,cost);}
    }
    if(best!==ans.loss)throw Error("nonoptimal");
    ++words;optimumCost+=best;
  }
  const prime=n=>{if(n<2)return false;for(let p=2;p*p<=n;++p)if(n%p===0)return false;return true;};
  for(const q of [17,23,31,43,59,73,89]){
    const B=3*q,A=Array.from({length:q},(_,t)=>t+B*(t*t%q)+B*B*(t*t*t%q));
    const sums=new Set();
    for(let i=0;i<q;++i)for(let j=i;j<q;++j)for(let k=j;k<q;++k){
      const v=A[i]+A[j]+A[k];if(sums.has(v))throw Error("power sum donor");sums.add(v);
    }
    let P=30*q**3+1;while(!prime(P))++P;
    const r=Math.floor(q/8),T=Math.floor(P/(2*r));
    let best={occupied:0};
    for(let it=0;it<96;++it){
      const mul=1+(1234567*(it+5)+97531*it*it)%(P-1),add=(1028647*(it+1)+73*it**2)%P;
      const positions=A.map(a=>1+(mul*a+add)%P),cells=Array(2*r).fill(0);
      for(const a of positions){const i=Math.floor((a-1)/T);if(i<cells.length)++cells[i];}
      const occupied=cells.filter(x=>x>0).length;
      if(occupied>best.occupied)best={occupied,mul,add,positions,cells};
    }
    if(3*(best.occupied-r)<r)throw Error("cube-root-size support witness");
    const realSums=new Set();
    for(let i=0;i<q;++i)for(let j=i;j<q;++j)for(let k=j;k<q;++k){
      const z=best.positions[i]+best.positions[j]+best.positions[k];
      if(realSums.has(z))throw Error("final affine donor");realSums.add(z);
    }
    const result=optimal(best.cells);
    if(result.loss<best.occupied-r)throw Error("lower bound");
    rigorous.push({q,P,r,T,affineMultiplier:best.mul,affineOrigin:best.add,occupied:best.occupied,
      sitesNecessarilyDeleted:result.loss,distinctTriples:realSums.size});
  }
  return {weightWords:words,thresholdTests,legalAlternatives:subsetAlternatives,totalOptimalCost:optimumCost,rigorous};
}

console.log(JSON.stringify(run(),null,2));
