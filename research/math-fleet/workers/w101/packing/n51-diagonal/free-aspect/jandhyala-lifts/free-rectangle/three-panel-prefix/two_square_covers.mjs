export function twoSquareCovers(hexMasks) {
  const inventories = new Set(hexMasks), bySide = new Map();
  const maximum = Math.max(...Array.from(new Set(hexMasks.map(h => h.length)))) * 4;
  const parts = Array.from({length: Math.ceil(maximum / 4)}, (_, j) =>
    Array.from({length: 16}, (_, bits) => {
      let area = 0;
      for (let i = 0; i < 4; i++) if (bits & (1 << i)) {
        const k = 4*j + i + 1;
        area += k*(k+1);
      }
      return area;
    }));
  let largest = 0;
  for (const h of inventories) {
    let area = 0;
    for (let j=0; j<h.length; j++) area += parts[j][parseInt(h[h.length-1-j],16)];
    const side = Math.sqrt(area);
    if (!Number.isInteger(side)) throw Error('Nonsquare area in '+h);
    const high = 4*(h.length-1) + 32-Math.clz32(parseInt(h[0],16));
    largest = Math.max(largest,high);
    if (!bySide.has(side)) bySide.set(side,[]);
    bySide.get(side).push([h,high]);
  }
  const matches = [];
  let sidePairs=0, included=0;
  for (let n=2; n<=largest; n++) {
    const area = n*(n+1)*(n+2)/3, full = (1n << BigInt(n))-1n;
    for (const [side, rows] of bySide) {
      const right = Math.sqrt(area-side*side);
      if (side>right || !bySide.has(right)) continue;
      sidePairs++;
      for (const [h,high] of rows) {
        if (high>n) continue;
        included++;
        const a=BigInt('0x'+h), b=full ^ a, bh=b.toString(16);
        if ((side!==right || a<b) && inventories.has(bh)) matches.push([n,side,right,h,bh]);
      }
    }
  }
  return {inventories:inventories.size, largest, distinctSides:bySide.size, sidePairs,
          included, matches};
}
