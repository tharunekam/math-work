
export function countWithoutFourSiteStar(width, height, pinned = false) {
  const size = width * height;
  if (size > 30) throw new RangeError("The bit-mask enumeration supports at most 30 sites");
  const edgeLists = new Map();
  const earlierNeighbors = Array.from({ length: size }, () => []);
  for (let i = 0; i < size; i++) {
    for (let j = i + 1; j < size; j++) {
      let dx = (i % width) - (j % width);
      let dy = Math.floor(i / width) - Math.floor(j / width);
      if (dx < 0 || (dx === 0 && dy < 0)) [dx, dy] = [-dx, -dy];
      const length = dx * dx + dy * dy;
      const direction = dx * (2 * height + 1) + dy + height;
      const mask = (1 << i) | (1 << j);
      const keys = pinned ? [length * size + i, length * size + j] : [length];
      for (const key of keys) {
        if (!edgeLists.has(key)) edgeLists.set(key, []);
        edgeLists.get(key).push({ mask, direction });
      }
      earlierNeighbors[j].push({ other: 1 << i, length });
    }
  }

  function popcount(bits) {
    let result = 0;
    while (bits) {
      bits &= bits - 1;
      result++;
    }
    return result;
  }
  const forbidden = Array.from({ length: size }, () => new Set());
  for (const edges of edgeLists.values()) {
    for (let i = 0; i < edges.length; i++) {
      for (let j = 0; j < i; j++) {
        if (edges[i].direction === edges[j].direction) continue;
        for (let k = 0; k < j; k++) {
          if (edges[k].direction === edges[i].direction || edges[k].direction === edges[j].direction) continue;
          const mask = edges[i].mask | edges[j].mask | edges[k].mask;
          if (popcount(mask) > 4) continue;
          const last = 31 - Math.clz32(mask);
          forbidden[last].add(mask ^ (1 << last));
        }
      }
    }
  }

  const frequencies = new Uint16Array((width - 1) ** 2 + (height - 1) ** 2 + 1);
  const allowedBySize = Array(size + 1).fill(0);
  const belowBySize = Array(size + 1).fill(0);
  let firstCounterexample = null;

  function visit(next, mask, sites) {
    if (next === size) {
      allowedBySize[sites]++;
      let rare = 0;
      for (const multiplicity of frequencies) {
        if (multiplicity > 0 && multiplicity <= sites) rare++;
      }
      if (rare < Math.floor(sites / 2)) {
        belowBySize[sites]++;
        firstCounterexample ??= { mask, sites, rare };
      }
      return;
    }
    visit(next + 1, mask, sites);
    for (const others of forbidden[next]) {
      if ((mask & others) === others) return;
    }
    for (const { other, length } of earlierNeighbors[next]) {
      if (mask & other) frequencies[length]++;
    }
    visit(next + 1, mask | (1 << next), sites + 1);
    for (const { other, length } of earlierNeighbors[next]) {
      if (mask & other) frequencies[length]--;
    }
  }

  visit(0, 0, 0);
  return {
    width, height, pinned,
    forbiddenSupports: forbidden.reduce((n, set) => n + set.size, 0),
    allowedBySize, belowBySize, firstCounterexample
  };
}

{
  const width = Number(process.argv[2] || 5);
  const height = Number(process.argv[3] || 5);
  const pinned = process.argv[4] === "pinned";
  console.log(JSON.stringify(countWithoutFourSiteStar(width, height, pinned)));
}
