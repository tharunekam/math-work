import {readFileSync} from "node:fs";
// Integer replay of the weighted five-cycle formula on three complete grids.
// Each coordinate below represents 1/(2N) of the original mass, so this also
// tests odd denominators without rounding a half or an edge product.
function verifyGrid(N) {
  const count = {denominator:N, weights:0, largeIndependentPair:0,
    allPairsLight:0, equalBalanced:0, testedEndpoints:0, feasibleEndpoints:0};
  for (let a=0; a<=N; ++a) for (let b=0; b<=N-a; ++b)
    for (let c=0; c<=N-a-b; ++c) for (let d=0; d<=N-a-b-c; ++d) {
      const w=[a,b,c,d,N-a-b-c-d].map(v=>2*v);
      const s=w.map((v,i)=>v+w[(i+2)%5]);
      const deficit=s.map(p=>N-p);
      const costs=deficit.map((p,i)=>Math.max(0,p)*Math.min(w[i],w[(i+2)%5]));
      const formula=Math.min(...costs);
      const energy=x=>x.reduce((r,v,i)=>r+v*x[(i+1)%5],0);
      let best=Infinity;
      for(let pivot=0;pivot<5;pivot++) for(let mask=0;mask<32;mask++){
        if((mask>>pivot)&1)continue;
        ++count.testedEndpoints;
        const x=w.map((v,i)=>((mask>>i)&1)?v:0);
        const residual=N-x.reduce((r,v)=>r+v,0);
        if(residual<0||residual>w[pivot])continue;
        ++count.feasibleEndpoints;
        x[pivot]=residual;
        best=Math.min(best,energy(x));
      }
      if(best!==formula)throw Error('Endpoint optimum mismatch on '+w);
      const i=costs.indexOf(formula), j=(i+2)%5;
      const y=[0,0,0,0,0];
      if (Math.min(...deficit)<=0) {
        count.largeIndependentPair++;
        const h=deficit.findIndex(v=>v<=0), k=(h+2)%5;
        y[h]=Math.min(w[h],N); y[k]=N-y[h];
      } else {
        count.allPairsLight++;
        y[i]=w[i]; y[j]=w[j];
        y[w[i]<=w[j]?(i+4)%5:(i+3)%5]=deficit[i];
        // Written after multiplying the normalized deficit identity by
        // 250(2N)^2, so there is no division or tolerance.
        const variance=s.reduce((z,p)=>z+(5*p-4*N)**2,0);
        const imbalance=deficit.reduce((z,p,k)=>z+p*Math.abs(w[k]-w[(k+2)%5]),0);
        if(50*costs.reduce((u,v)=>u+v,0)!==20*N*N-variance-25*imbalance)
          throw Error('Average-cost identity failed on '+w);
      }
      if(y.some((v,k)=>v<0||v>w[k])||y.reduce((u,v)=>u+v,0)!==N||energy(y)!==best)
        throw Error('Explicit optimal half failed on '+w);
      if(50*best>4*N*N)throw Error('1/50 bound failed');
      const equality=50*best===4*N*N;
      if(equality!==w.every(v=>5*v===2*N))throw Error('Equality test failed');
      if(equality)count.equalBalanced++;
      ++count.weights;
    }
  return count;
}

// Symbolic enumeration, independent of any grid or floating-point arithmetic.
// A coordinate state is 0 (empty), 1 (full), or 2 (strictly between).
function classifyPatterns() {
  const vertices=[0,1,2,3,4];
  const adjacent=(a,b)=>(a+1)%5===b||(b+1)%5===a;
  const stablePairs=vertices.map(i=>[i,(i+2)%5]);
  const records=[];
  for(let code=0;code<243;code++){
    const state=vertices.map(i=>Math.floor(code/3**i)%3);
    if(state.filter(v=>v===2).length>1)continue;
    const positive=vertices.filter(i=>state[i]!==0);
    const unfilled=vertices.filter(i=>state[i]!==1);
    const impossible=[positive,unfilled].map(set=>stablePairs.findIndex(pair=>set.every(i=>pair.includes(i))));
    if(impossible.some(i=>i>=0)){
      const side=impossible.findIndex(i=>i>=0);
      records.push({code,state,kind:side===0?'independent half':'independent complement',pair:stablePairs[impossible[side]]});
      continue;
    }
    let exchange;
    for(const h of positive)for(const z of unfilled){
      if(h===z||adjacent(h,z))continue;
      const lost=positive.filter(k=>adjacent(h,k));
      const gained=positive.filter(k=>adjacent(z,k));
      if(gained.every(k=>lost.includes(k))&&lost.some(k=>!gained.includes(k))){
        exchange=[h,z];break;
      }
    }
    if(exchange){
      records.push({code,state,kind:'strict descent',exchange});
      continue;
    }
    let candidate;
    for(const [a,b] of stablePairs)for(const t of [(a+3)%5,(a+4)%5]){
      if(state[a]===1&&state[b]===1&&positive.includes(t)&&positive.every(k=>k===a||k===b||k===t)){
        candidate=[a,b,t];break;
      }
    }
    if(!candidate)throw Error('Missing symbolic endpoint '+code);
    records.push({code,state,kind:'explicit candidate',candidate});
  }
  if(records.length!==112)throw Error('Incomplete endpoint state table');
  return records;
}

const original = JSON.parse(readFileSync(process.argv[2],'utf8'));
const states = classifyPatterns();
const grids = [23,30,40].map(verifyGrid);
if(JSON.stringify(original.states)!==JSON.stringify(states) ||
   JSON.stringify(original.grids)!==JSON.stringify(grids))
  throw Error('Published state or grid table differs from exact replay');
console.log(JSON.stringify({states:states.length,grids}));
