/** The published nine-black reset forces one alternating pair every nine
 * ticks. Start from all remaining suffixes at the last full nine-tick
 * block, then apply each of the remaining black ticks with a free exterior.
 * This is a physical upper bound on reachable rows, so it can also be used
 * when the retained width ends inside the determined alternating prefix.
 */
export function warmedStrip(width, follow) {
  const cache = new Map();
  function values(ticks) {
    if (cache.has(ticks)) return cache.get(ticks);
    const pairs = Math.floor(ticks/9);
    const fixed = Math.min(width, 2*pairs);
    if (width-fixed>23) throw Error('The free suffix is too wide to enumerate');
    let prefix = 0;
    for (let bit=1; bit<fixed; bit+=2) prefix += 2**bit;
    let rows = Array.from({length: 2**(width-fixed)}, (_,i) => prefix+i*2**fixed);
    for (let i=0; i<ticks%9; i++) rows = follow(rows,1,width);
    cache.set(ticks,rows);
    return rows;
  }
  return {
    all: 0,
    step(ticks,bit) {
      if (bit!==1) throw Error('Warm initialization applies to leading black ticks');
      return ticks+1;
    },
    values, nodes: () => 0, frontiers: () => 0
  };
}
