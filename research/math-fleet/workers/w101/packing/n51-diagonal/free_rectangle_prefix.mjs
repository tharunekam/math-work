export function findSquareCovers(maxLabel, rows, nodeLimit = 10000000) {
  const target = (1n << BigInt(maxLabel)) - 1n;
  const candidates = rows.map(r => ({...r,bits:BigInt("0x"+r.mask)}))
    .filter(r => !(r.bits & ~target));
  const byLabel = Array.from({length:maxLabel}, () => []);
  for (const row of candidates)
    for (let i=0; i<maxLabel; i++) if ((row.bits >> BigInt(i)) & 1n) byLabel[i].push(row);
  const failed = new Set(), selected = [];
  let nodes=0,capped=false;
  function search(remaining) {
    if (!remaining) return true;
    if (++nodes > nodeLimit) { capped=true; return false; }
    if (failed.has(remaining)) return false;
    let best=null;
    for (let i=0; i<maxLabel; i++) {
      if (!((remaining>>BigInt(i))&1n)) continue;
      const options=[];
      for (const row of byLabel[i]) {
        if (!(row.bits & ~remaining)) options.push(row);
        if (best !== null && options.length >= best.length) break;
      }
      if (!options.length) { failed.add(remaining); return false; }
      if (best===null||options.length<best.length) best=options;
    }
    for (const row of best) {
      selected.push(row.mask);
      if(search(remaining ^ row.bits))return true;
      selected.pop();
      if(capped)return false;
    }
    failed.add(remaining);return false;
  }
  const found=search(target);
  return {maxLabel, candidates:candidates.length, nodes, status:found?"witness":capped?"partial":"excluded-from-catalogue",
    solution:found?selected:null};
}
