/** Replace the panels intersecting one new physical rectangle and
 * re-cover exactly the remaining labels of those intersected panels.
 * Unaffected panels keep their geometry. Every emitted cover is checked. */
function exchangeCovers(rows, seed, coverRemainder, gate, maxDamaged=3, maxOrder=23) {
  const masks=rows.map(r=>BigInt('0x'+r[2])),full=seed.reduce((s,i)=>s|masks[i],0n);
  const memo=new Map(),result=new Map(),sourceKeys=new Set(seed),seenBeforeGate=new Set();
  let tested=0,stripRejected=0;
  function fill(m) {
    if(!m)return [];
    if(memo.has(m))return memo.get(m);
    const ids=[],sub=[];for(let j=0;j<rows.length;j++)if((masks[j]&~m)===0n){ids.push(j);sub.push(rows[j]);}
    const r=coverRemainder(sub,m.toString(16),80);
    const out=r.ids.map(j=>ids[j]);memo.set(m,out);return out;
  }
  function keep(ids) {
    if(ids.length>maxOrder)return;
    ids.sort((a,b)=>a-b);const key=ids.join(',');if(seenBeforeGate.has(key))return;
    seenBeforeGate.add(key);
    let used=0n;for(const i of ids){if(used&masks[i])throw Error('exchange overlap');used|=masks[i];}
    if(used!==full)throw Error('exchange lost labels');tested++;
    const verdict=gate(518,ids.map(i=>rows[i].slice(0,2)));
    if(verdict.possible)result.set(key,ids);else stripRejected++;
  }
  for(let id=0;id<rows.length;id++){
    if(sourceKeys.has(id))continue;
    const lost=seed.filter(j=>Boolean(masks[j]&masks[id]));
    if(lost.length>maxDamaged)continue;
    const remain=lost.reduce((s,i)=>s|masks[i],0n)^masks[id];
    keep(seed.filter(i=>!lost.includes(i)).concat([id],fill(remain)));
  }
  for(const id of seed) {
    const r=rows[id][3];if(r[0]==='slice')keep(seed.filter(i=>i!==id).concat([r[1],r[2]]));
  }
  return {tested,stripRejected,results:[...result.values()].sort((a,b)=>a.length-b.length)};
}
export {exchangeCovers};