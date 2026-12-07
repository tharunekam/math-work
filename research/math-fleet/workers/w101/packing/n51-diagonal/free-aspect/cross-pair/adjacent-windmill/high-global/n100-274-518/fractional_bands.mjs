/** Necessary continuous row-capacity certificate for a fixed macro. Each
 * other rectangle meeting one of the four open side bands is absent from
 * the other three. It can supply at most max(w,h) cross sections.
 * A nonnegative integer price per rectangle gives a verifiable upper bound
 * on supplied price. The cheapest exact width cover gives a lower bound on
 * the price in every row of each band. Subgradient search only proposes
 * prices; rejection requires an exact integral strict inequality. */
function fractionalBands(labels,patterns) {
  const cache=new Map(),capacity=labels.map(k=>k+1);
  function covers(width) {
    if(cache.has(width))return cache.get(width);
    const [left,right]=patterns[width],rows=[];
    for(let k=0;k<left.length;k++){
      const ids=[];for(let t=left[k];t;t&=t-1)ids.push(31-Math.clz32(t&-t));
      for(let t=right[k];t;t&=t-1)ids.push(26+31-Math.clz32(t&-t));rows.push(ids);
    }
    cache.set(width,rows);return rows;
  }
  function minimum(rows,prices) {
    let best=Infinity,chosen;
    for(const row of rows){let sum=0;for(const i of row)sum+=prices[i];
      if(sum<best){best=sum;chosen=row;}}
    return [best,chosen];
  }
  function verify(widths,spans,prices) {
    if(prices.length!==labels.length||prices.some(v=>!Number.isSafeInteger(v)||v<0))throw Error('Invalid integral prices');
    let required=0;const supply=prices.reduce((s,v,i)=>s+v*capacity[i],0),minimumPrices=[];
    for(let g=0;g<widths.length;g++){
      const m=widths[g]?minimum(covers(widths[g]),prices)[0]:0;
      minimumPrices.push(m);required+=m*spans[g];
    }
    return {supply,required,minimumPrices};
  }
  function search(widths,spans,iterations=120) {
    const groups=widths.map((w,i)=>[w,spans[i]]).filter(([w])=>w>0);
    if(groups.some(([w])=>!covers(w).length))return {status:'width-excluded'};
    const n=labels.length,power=Array(n).fill(0);let bestRatio=0;
    for(let t=0;t<iterations;t++){
      const mass=power.map(Math.exp),unit=mass.map((v,i)=>v/capacity[i]),grad=new Float64Array(n);
      let demand=0;
      for(const [w,h] of groups){const [cost,row]=minimum(covers(w),unit);
        demand+=h*cost;for(const i of row)grad[i]+=h/capacity[i];}
      const ratio=demand/mass.reduce((a,b)=>a+b,0);bestRatio=Math.max(bestRatio,ratio);
      if(ratio>1.000000001){
        const scale=10000000/Math.max(...unit),prices=unit.map(a=>Math.round(a*scale));
        const v=verify(widths,spans,prices);if(v.required>v.supply)return {status:'excluded',iteration:t,prices,...v};
      }
      const max=Math.max(1,...grad),step=1.7/(max*Math.sqrt(1+t/48));
      for(let i=0;i<n;i++)power[i]+=step*grad[i];
      const peak=Math.max(...power);for(let i=0;i<n;i++)power[i]-=peak;
    }
    return {status:'unresolved',bestRatio};
  }
  return {verify,search};
}
export {fractionalBands};