// Exact half-cell stripe charges for up to 64 rectangle labels. This is the
// arbitrary-width mask version of n51-diagonal/partial_stripe_feasibility.mjs.
export function stripeMasks(labels) {
  const w=labels.map(k=>BigInt((k+(k%2))/2));
  const offset=w.reduce((a,b)=>a+b,0n), unit=1n<<offset;
  const where=new Map(labels.map((_,i)=>[1n<<BigInt(i),i]));
  const cache=new Map([[0n,unit]]);
  function charges(mask) {
    const hit=cache.get(mask);
    if(hit!==undefined)return hit;
    const bit=mask&-mask,weight=w[where.get(bit)],prior=charges(mask^bit);
    const result=(prior<<weight)|(prior>>weight);
    if(cache.size>=150000){cache.clear();cache.set(0n,unit);}
    cache.set(mask,result);
    return result;
  }
  return (remaining,fixedX,fixedY,frontier)=>{
    const rest=charges(remaining), d=BigInt(Math.abs(fixedY));
    const allowed=charges(fixedX)&(rest<<d)&(rest>>d);
    return Boolean(allowed) && (!frontier || frontier(allowed,offset));
  };
}
