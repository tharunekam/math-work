// Fix two disjoint catalogued squares. The complement has one prospective
// square area and a prescribed small tile count. Eight low label bits index
// compatible partners. Coordinate search remains necessary for each residual.
export function twoAnchorsSmallRemainder(raw, low, high, minCount, maxCount) {
  const tables = Array.from({length: 4}, () => new Uint32Array(65536));
  const counts = new Uint8Array(65536);
  for (let word = 1; word < 65536; word++) {
    const least = word & -word, pos = 31 - Math.clz32(least), rest = word ^ least;
    counts[word] = 1 + counts[rest];
    for (let block = 0; block < 4; block++) {
      const k = block * 16 + pos + 1;
      tables[block][word] = tables[block][rest] + k * (k + 1);
    }
  }
  if (high > 64) throw Error("This area table supports at most 64 labels");
  const boards = raw.map(mask => {
    let m = mask, count = 0, area = 0, index = 0;
    while (m) {
      const word = Number(m & 65535n);
      count += counts[word]; area += tables[index++][word]; m >>= 16n;
    }
    const side = Math.sqrt(area);
    if (!Number.isInteger(side)) throw Error("Non-square input");
    return {mask, count, side, max:mask.toString(2).length, key:Number(mask & 255n)};
  });
  const rows = [];
  for (let n = low; n <= high; n++) {
    const total = n * (n + 1) * (n + 2) / 3;
    if (total % 4) continue;
    const full = (1n << BigInt(n)) - 1n;
    const groups = new Map(), remaining = new Map();
    for (const b of boards) {
      if (b.max > n) continue;
      if (!groups.has(b.side)) groups.set(b.side, {boards:[], keys:new Map(), maxCount:0});
      const group = groups.get(b.side);
      group.boards.push(b);
      group.maxCount = Math.max(group.maxCount, b.count);
      if (!group.keys.has(b.key)) group.keys.set(b.key, []);
      group.keys.get(b.key).push(b);
    }
    let pairs = 0, disjoint = 0;
    const sides = [...groups.keys()].sort((a,b) => a-b);
    for (let i=0;i<sides.length;i++) for (let j=i;j<sides.length;j++) {
      const s=sides[i], t=sides[j], sq=total-s*s-t*t;
      const side=Math.sqrt(sq);
      if (!Number.isInteger(side) || side<16 || side%2) continue;
      let first=groups.get(s), second=groups.get(t);
      if (first.maxCount+second.maxCount<n-maxCount) continue;
      if (first.boards.length>second.boards.length) [first,second]=[second,first];
      for (const a of first.boards) {
        if (a.count+second.maxCount<n-maxCount) continue;
        const allowed=255^a.key;
        for (let key=allowed;;key=(key-1)&allowed) {
          const bs=second.keys.get(key);
          if (bs) for (const b of bs) {
            if (s===t && b.mask<=a.mask) continue;
            const count=n-a.count-b.count;
            if (count<minCount || count>maxCount) continue;
            pairs++;
            if (a.mask&b.mask) continue;
            disjoint++;
            const need=full^a.mask^b.mask;
            if (need.toString(2).length>=side || remaining.has(need)) continue;
            let stripe=1n, sum=0;
            for (let k=1;k<=n;k++) if (need&(1n<<BigInt(k-1))) {
              const weight=k+(k%2);stripe|=stripe<<BigInt(weight);sum+=weight;
            }
            if (sum%2 || !(stripe&(1n<<BigInt(sum/2)))) continue;
            remaining.set(need,{n,known:[a.mask.toString(16),b.mask.toString(16)],
              knownSides:[a.side,b.side],need:need.toString(16),side,count});
          }
          if (!key) break;
        }
      }
    }
    rows.push({n, tested:pairs, disjoint, residuals:[...remaining.values()]});
  }
  return rows;
}