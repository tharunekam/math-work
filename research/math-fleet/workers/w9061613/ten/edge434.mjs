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

const a=[[0,1],[6,0],[9,1]], b=[[2,3],[3,0]], step=scanRows(7);
function rows(P,m){
  const sets=[new Set([0])];
  for(let i=0;i<m;i++){
    const hole=P.reduce((s,[x,y])=>s+(x===i?2**y:0),0),next=new Set;
    for(const u of sets[i])for(const v of step(u,hole))next.add(v);
    sets.push(next);
  }
  return sets;
}
const A=rows(a,30), B=rows(b,4)[4],phaseEntries=[];
if(A[24].size!==A[30].size||[...A[30]].some(s=>!A[24].has(s)))throw Error('failed six-step recurrence');
for(let k=24;k<30;k++){
  let joins=0;
  for(const q of A[k]){
    const x=Math.floor(q/512),y=q%512;
    for(let i=0;i<4;i++)for(let j=0;j<4;j++){
      const u=(127&~y)|(i<<7),v=(127&~x)|(j<<7);
      if(!(u&y)&&!(v&x)&&B.has(u*512+v))joins++;
    }
  }
  if(joins)throw Error('unexpected seam');
  phaseEntries.push({length:k,near:A[k].size,far:B.size,joins});
}
console.log(JSON.stringify({phases:phaseEntries,cycle:[24,30]}));
