/** Construct twelve colors on a 13-point completion. No stored assignments are read. */
export function completedRows(large) {
  const rows = large.slice();
  for (let high = 1; high < 13; high++) for (let low = 0; low < high; low++) {
    const pair = (1 << high) | (1 << low);
    if (!large.some(m => (m & pair) === pair)) rows.push(pair);
  }
  return rows;
}
function countBits(value) {
  let count = 0;
  while (value) { value &= value-1; count++; }
  return count;
}
function chooseColors(ordinary, multiplier) {
  const unassigned = 12;
  const slots = ordinary.map(mask => ({mask, domain: 4095 ^ (mask & 4095), color: unassigned}));
  for (const slot of slots) slot.free = countBits(slot.domain);
  for (let step = 0; step < slots.length; step++) {
    let chosen;
    for (const slot of slots)
      if (slot.color === unassigned && (!chosen || slot.free < chosen.free)) chosen = slot;
    if (!chosen || chosen.free === 0) return null;
    let color = 0;
    for (let i=0; i<12; i++) {
      color = (multiplier * i) % 12;
      if (chosen.domain & (1 << color)) break;
    }
    chosen.color = color;
    const bit = 1 << color;
    for (const slot of slots)
      if (slot.color === unassigned && (slot.mask & chosen.mask) && (slot.domain & bit)) {
        slot.domain ^= bit;
        slot.free--;
      }
  }
  return slots.map(s => s.color).concat(Array.from({length:12}, (_,i) => i));
}
export function greedy(large) {
  const ordered = large.slice().sort((a,b) => a-b);
  const rows = completedRows(ordered);
  const ordinary = rows.slice(0,-12);
  if (rows.slice(-12).some((v,i) => v!==((1<<12)|(1<<i)))) throw Error("expected the twelve spokes");
  for (const multiplier of [1,7]) {
    const colors = chooseColors(ordinary,multiplier);
    if (colors) {
      let code = 0n;
      for (let i=colors.length-1; i>=0; i--) code = (code<<4n)+BigInt(colors[i]);
      return {rows,colors,code,multiplier};
    }
  }
  throw Error("both deterministic passes failed");
}

/** Independent audit compares every intersecting physical pair to the emitted digits. */
export function replay(large) {
  const certificate = greedy(large);
  const {rows,colors,multiplier} = certificate;
  let word = certificate.code, intersections = 0;
  for (let i=0; i<rows.length; i++) {
    if (Number(word & 15n)!==colors[i] || colors[i]>=12) throw Error("palette digit");
    word >>= 4n;
    for (let j=0; j<i; j++) if (rows[i] & rows[j]) {
      intersections++;
      if (colors[i]===colors[j]) throw Error("intersecting blocks share a color");
    }
  }
  if (word!==0n || new Set(rows).size!==rows.length) throw Error("physical line set");
  for (let high=1; high<13; high++) for(let low=0; low<high; low++) {
    const pair=(1<<high)|(1<<low);
    if(rows.filter(m => (m&pair)===pair).length!==1) throw Error("physical pair coverage");
  }
  return {assignments: rows.length, intersections, multiplier, code:certificate.code.toString()};
}
