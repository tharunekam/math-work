function verifyOccurrenceRUP(n, source, units, learned) {
  const value = new Int8Array(n+1);
  const occurrence = Array.from({length:2*n+2},()=>[]);
  const literals = [], remaining = [], trail = [];
  const index = (l) => 2*Math.abs(l)+(l<0 ? 1 : 0);
  const truth = (l) => value[Math.abs(l)]*(l<0 ? -1 : 1);
  let cursor=0, propagations=0;
  function assign(l) {
    if (truth(l)!==0) return truth(l)>0;
    value[Math.abs(l)] = l>0 ? 1 : -1;
    trail.push(l);
    return true;
  }
  function add(row) {
    const id=literals.length;
    literals.push(row);
    let count=0;
    for (const l of row) {
      occurrence[index(l)].push(id);
      if (truth(l)>=0) count++;
    }
    remaining.push(count);
    return id;
  }
  function propagate(changes) {
    while (cursor<trail.length) {
      const forced=trail[cursor++];
      propagations++;
      for (const id of occurrence[index(-forced)]) {
        if (changes) changes.push(id);
        const open=--remaining[id];
        if (open<=0) return false;
        if (open>1) continue;
        const last=literals[id].find(l=>truth(l)>=0);
        if (last===undefined || !assign(last)) return false;
      }
    }
    return true;
  }
  for (const row of source) add(row);
  if (!learned.length || learned.at(-1).length) throw Error('missing final empty clause');
  let feasible=!source.some(row=>!row.length);
  for (const row of source) if (row.length===1) feasible=assign(row[0])&&feasible;
  for (const u of units) feasible=assign(u)&&feasible;
  if (!feasible || !propagate(null)) return propagations;
  for (const row of learned) {
    const start=trail.length, changes=[];
    let consistent=true;
    for (const l of row) { if (!assign(-l)) { consistent=false;break; } }
    if (consistent && propagate(changes)) throw Error('non-RUP clause '+row.join(','));
    for (const id of changes) remaining[id]++;
    while (trail.length>start) value[Math.abs(trail.pop())]=0;
    cursor=start;
    const id=add(row);
    if (!remaining[id]) return propagations;
    if (remaining[id]===1) {
      const last=row.find(l=>truth(l)>=0);
      if (last===undefined || !assign(last) || !propagate(null)) return propagations;
    }
  }
  throw Error('final clause failed to close');
}
export {verifyOccurrenceRUP};
