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
function obstruction(d,A,B){const scan=scanRows(d),base=2**(d+2),low=2**d-1,M=new Map();function next(S,h){let W=new Set;for(let q of S){let k=q+base*base*h;if(!M.has(k))M.set(k,scan(q,h));for(let w of M.get(k))W.add(w);}return W}const mask=(P,i)=>P.reduce((u,[x,y])=>u+(x===i&&y<d?2**y:0),0),series=[new Set([0])];let F=new Set([0]);for(let i=0;i<4;i++)F=next(F,mask(B,i));let first=null,counts=[];for(let i=0;i<60;i++){let U=series[i],matches=0;for(let q of U){let a=Math.floor(q/base),b=q%base;for(let j=0;j<4;j++)for(let k=0;k<4;k++){let x=(low&~b)|(j<<d),y=(low&~a)|(k<<d);if(!(x&b)&&!(y&a)&&F.has(x*base+y))matches++;}}if(i>=24)counts.push([i,U.size,matches]);if(i>=21&&series[i-6].size===U.size&&[...U].every(q=>series[i-6].has(q))){first=i-6;break;}series.push(next(U,mask(A,i)));}return {d,first,counts,far:F.size}}
const T=[[[2,3],[3,0],[6,1]],[[3,0],[6,1],[9,1]],[[0,1],[6,0],[9,1]]];
const results=T.map(p=>obstruction(10,p,[[2,3],[3,0]]));
if(results.some(r=>r.first===null||r.first>31||r.counts.some(q=>q[2]!==0)))throw Error('counterexample');
console.log(JSON.stringify(results));
