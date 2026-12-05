// Check every catalogue exact cover of a full oblong prefix, without fixing
// an anchor square. Each mask has bit k-1 set precisely for its oblong k.
export function coverPrefixes(input, low = 39, high = 126) {
  const boards = [...new Set(input)].map(hex => {
    const value = BigInt("0x" + hex);
    const labels = [];
    let k = 1;
    for (let m = value; m; m >>= 1n, ++k) if (m & 1n) labels.push(k);
    return {hex, value, labels, maximum:labels.at(-1)};
  }).filter(row => row.maximum <= high).sort((a,b) => a.maximum-b.maximum);
  const singles = new Set(boards.map(row => row.value));
  const words = Math.ceil(boards.length/32);
  const columns = Array.from({length:high+1}, () => new Uint32Array(words));
  for (const [j,row] of boards.entries())
    for (const k of row.labels) columns[k][j >>> 5] |= 1 << (j & 31);
  const frequency = new Uint32Array(high+1);
  const cases = [];
  let upper = 0;
  for (let n = 1; n <= high; ++n) {
    while (upper < boards.length && boards[upper].maximum <= n) {
      for (const k of boards[upper].labels) ++frequency[k];
      ++upper;
    }
    if (n < low || (n*(n+1)*(n+2)/3) % 4) continue;
    const prefix = (1n << BigInt(n))-1n;
    let rootLabel = 1;
    for (let k = 2; k <= n; ++k) if (frequency[k] < frequency[rootLabel]) rootLabel=k;
    const dead = new Set();
    let nodes=0, tried=0;
    function complete(need, ids) {
      ++nodes;
      if (need === 0n) return [];
      if (singles.has(need)) return [need.toString(16)];
      if (!ids.length || dead.has(need)) return null;
      const count = new Uint32Array(n+1);
      for (const j of ids) for (const k of boards[j].labels) ++count[k];
      let selected = 0, k=1;
      for (let m=need; m; m >>= 1n, ++k) {
        if (!(m & 1n)) continue;
        if (!count[k]) {
          dead.add(need);
          return null;
        }
        if (!selected || count[k] < count[selected]) selected=k;
      }
      const bit = 1n << BigInt(selected-1);
      for (const j of ids) {
        const row = boards[j];
        if (!(row.value & bit)) continue;
        const next = need ^ row.value;
        if (singles.has(next)) return [row.hex,next.toString(16)];
        const remaining = ids.filter(i => !(boards[i].value & row.value));
        const solution = complete(next,remaining);
        if (solution !== null) return [row.hex,...solution];
      }
      dead.add(need);
      return null;
    }
    let result=null;
    for (let j=0; j < upper && result===null; ++j) {
      const first=boards[j];
      if (!first.labels.includes(rootLabel) || first.value===prefix) continue;
      ++tried;
      const need=prefix ^ first.value;
      if (singles.has(need)) {
        result=[first.hex,need.toString(16)];
        break;
      }
      const pool = new Uint32Array(Math.ceil(upper/32));
      pool.fill(0xffffffff);
      for (const k of first.labels)
        for (let i=0; i<pool.length; ++i) pool[i] &= ~columns[k][i];
      const ids=[];
      for (let i=0; i<pool.length; ++i) {
        let word=pool[i];
        while (word) {
          const bit=word & -word;
          const id=32*i+31-Math.clz32(bit);
          if (id<upper) ids.push(id);
          word=(word ^ bit) >>> 0;
        }
      }
      const solution=complete(need,ids);
      if (solution!==null) result=[first.hex,...solution];
    }
    cases.push({n,eligible:upper,rootLabel,tried,nodes,result});
  }
  return {unique:boards.length,rows:cases};
}
