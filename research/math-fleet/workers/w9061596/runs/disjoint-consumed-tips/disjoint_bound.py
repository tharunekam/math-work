"""Evaluate a packing upper bound for disjoint sets of current component tips."""
from pathlib import Path
p=Path(__file__).parent
s=(p/'replay-bounds.mjs').read_text()
i=s.index('    let total = leafBound(spent, threshold);')
j=s.index('    return total < scale',i)
s=s[:i]+'''    const b = 6 - spent;
    const countMasks = 1 << tops.length;
    const pop = Array(countMasks).fill(0);
    for (let m=1;m<countMasks;m++) pop[m]=pop[m>>1]+(m&1);
    const choices = new Map();
    for (const c of candidates) {
      if (!c.mask || c.prime <= threshold || c.cost > b) continue;
      const key = c.mask*(b+1)+c.cost;
      const old = choices.get(key) || 0n;
      if (ceilDiv(2n*scale,c.prime+1n) <= old) continue;
      choices.set(key,maximum(old,pathMass(c.prime)));
    }
    const dp=new Map([[0,0n]]);
    for (const [key,weight] of choices) {
      const mask = Math.floor(key/(b+1)), cost=key%(b+1);
      for (const [dkey,val] of [...dp]) {
        const used=Math.floor(dkey/(b+1)), paid=dkey%(b+1);
        if ((mask&used) || paid+cost>b) continue;
        const target=(mask|used)*(b+1)+paid+cost;
        dp.set(target,maximum(dp.get(target)||0n,val+weight));
      }
    }
    let total=0n;
    for (const [key,w] of dp) {
       const used=Math.floor(key/(b+1)), paid=key%(b+1);
       // Use the original tail allowance for all leaves above the horizon.
       const tailAdjustment=ceilDiv(4n*scale*BigInt(8-spent),horizon+2n)-ceilDiv(4n*scale*BigInt(8-spent-paid),horizon+2n);
       total=maximum(total, w + BigInt(tops.length-pop[used])*beyond + leafBound(spent+paid,threshold) + tailAdjustment);
    }
''' + s[j:]
(p/'packing-upper.mjs').write_text(s)
