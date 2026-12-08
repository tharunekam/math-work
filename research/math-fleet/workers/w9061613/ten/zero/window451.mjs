// Sweep the inward tile anchor in increasing order. Every two V orientations
// with the same bounding box meet where the first horizontal arm crosses the
// second vertical arm, so each anchor selects zero or one of its four shapes.
function scanRows(depth) {
  const base = 2 ** (depth + 2),
    low = 2 ** depth - 1;
  const shapes = [];
  for (let j = 0; j < depth; j++) {
    const bits = [];
    for (const a of [0, 2])
      for (const b of [0, 2]) {
        const thin = 1 << (j + b),
          row = [thin, thin, thin];
        row[a] = 7 << j;
        bits.push(row);
      }
    shapes.push(bits);
  }
  return function successors(state, holes = 0) {
    const old = Math.floor(state / base),
      carry = state % base,
      result = new Set();
    if (old & holes) return result;

    function visit(j, x, y, z) {
      if (j === depth) {
        result.add(y * base + z);
        return
      }
      const bit = 1 << j;
      if (x & bit) visit(j + 1, x, y, z);
      for (const [a, b, c] of shapes[j]) {
        if (!((x | a) & bit) || (x & a) || (y & b) || (z & c)) continue;
        visit(j + 1, x | a, y | b, z | c);
      }
    }
    visit(0, old | holes, carry, 0);
    return result;
  };
}

const points=[[0,3],[3,2],[1,12]],scan=scanRows(19);let Z=new Set([0]);const sizes=[1];for(let x=0;x<22;x++){const h=points.reduce((s,[a,b])=>s+(x===a?2**b:0),0),Q=new Set;for(const a of Z)for(const b of scan(a,h))Q.add(b);Z=Q;sizes.push(Z.size);}if(Z.size)throw Error('surviving frontier');console.log(JSON.stringify(sizes));
