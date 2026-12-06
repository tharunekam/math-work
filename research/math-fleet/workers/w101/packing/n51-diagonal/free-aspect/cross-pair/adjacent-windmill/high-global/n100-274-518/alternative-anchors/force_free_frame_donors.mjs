/** Insert a newly obtained physical rectangle into a legal disjoint seed
 * panel partition. Retain unaffected panels and minimize a cover of just
 * the displaced raw labels. A bounded minimum search can always fall back
 * to the individual oblongs; every output is checked against the target. */
export function forceDonors(target,seed,catalogue,newDonors,minimize,gate,{maxDamaged=4,maxOrder=23,budget=500}={}) {
  const mask=BigInt('0x'+target),items=new Map;
  const key=r=>r.slice(0,3).join('/');
  for(const r of [...catalogue,...seed,...newDonors])if(!items.has(key(r)))items.set(key(r),r);
  const all=[...items.values()].map(r=>[BigInt('0x'+r[2]),r]),selected=seed.map(r=>[BigInt('0x'+r[2]),r]);
  const single=new Map(all.filter(([m])=>m&&!(m&(m-1n))).map(([m,r])=>[m,r]));
  const memo=new Map,seen=new Set,out=[],stats={tried:0,overBudget:0,rawFallback:0,withinOrder:0,stripRejected:0};
  for(const r of newDonors){
    const b=BigInt('0x'+r[2]);if(b&~mask)continue;
    const bad=selected.filter(([m])=>m&b),safe=selected.filter(([m])=>!(m&b)).map(p=>p[1]);
    if(bad.length>maxDamaged){stats.overBudget++;continue;}
    stats.tried++;const rest=bad.reduce((m,p)=>m|p[0],0n)^b;
    if(!memo.has(rest)){
      let found=[];
      if(rest){
        const sub=all.filter(([m])=>!(m&~rest)).map(p=>p[1]),v=minimize(sub,rest.toString(16),budget);
        if(v.complete&&Number.isFinite(v.count))found=v.ids.map(i=>sub[i]);
        else {stats.rawFallback++;for(let z=rest;z;z&=z-1n){const p=single.get(z&-z);if(!p)throw Error('missing raw fallback');found.push(p);}}
      }
      memo.set(rest,found);
    }
    const boxes=[...safe,r,...memo.get(rest)];
    if(boxes.length>maxOrder)continue;
    let used=0n;for(const z of boxes){const u=BigInt('0x'+z[2]);if(u&used)throw Error('overlap in panel inventory');used|=u;}
    if(used!==mask)throw Error('partition omitted raw label');
    const signature=boxes.map(key).sort().join(',');if(seen.has(signature))continue;seen.add(signature);stats.withinOrder++;
    const test=gate(518,boxes.map(z=>z.slice(0,2)));
    if(!test.possible){stats.stripRejected++;continue;}
    out.push(boxes);
  }
  return {stats,partitions:out};
}