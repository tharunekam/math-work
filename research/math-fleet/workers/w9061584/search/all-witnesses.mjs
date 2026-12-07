export function allWitnessRows() {
  const goals = [2,6,14,18,22,26,34,38,42,46,54,58,62];
  const candidates = new Map(goals.map(d => [d, new Map()]));
  const divisors = Array.from({length:31}, (_,i) => 2*i+1).filter(q => q%5 !== 0);
  function gcd(a,b) { while (b) [a,b]=[b,a%b]; return a; }

  function visit(start,delta,key,summands) {
    const pool=candidates.get(delta);
    if (pool && (!pool.has(key) || pool.get(key).length>summands.length))
      pool.set(key,summands.slice());
    for (let i=start;i<divisors.length;i++) {
      const q=divisors[i];
      if (delta+q>62) break;
      const factor=q/gcd(q,27);
      const next=key*(factor/gcd(key,factor));
      summands.push(q);
      visit(i+1,delta+q,next,summands);
      summands.pop();
    }
  }
  visit(0,0,1,[]);
  const result=new Map();
  for (const [d, pool] of candidates) {
    const keep=[];
    for (const [key, sums] of [...pool.entries()].sort((a,b)=>a[0]-b[0]))
      if (!keep.some(([k])=>key%k===0)) keep.push([key,sums]);
    result.set(d,keep);
  }
  return result;
}
