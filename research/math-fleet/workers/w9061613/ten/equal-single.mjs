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

function replay(){
  const move=scanRows(5),p=x=>(x===0||x===2)?1:0,base=128,mask=31;
  let A=new Set([0]),B=new Set([0]);const history=[],phases=[];let cycle;
  for(let i=0;i<4;i++){const W=new Set;for(let u of B)for(let w of move(u,p(i)))W.add(w);B=W}
  for(let i=0;i<=90;i++){
    let joins=0;
    if(i>=24&&i%6===4){
      for(const s of A){let u=Math.floor(s/2),a=Math.floor(u/base),b=u%base;
        for(let j=0;j<4;j++)for(let k=0;k<4;k++){
          let x=(mask&~b)|(j<<5),y=(mask&~a)|(k<<5);
          if(!(x&b)&&!(y&a)&&B.has(x*base+y))joins++;
        }
      }
      phases.push([i,A.size,joins]);if(joins)throw Error('nonempty seam');
    }
    if(i>=21&&A.size===history[i-6].size&&[...A].every(s=>history[i-6].has(s))){cycle=[i-6,i];break}
    history.push(A);
    let W=new Set;
    for(const t of A){
      let u=Math.floor(t/2),tag=t%2;
      for(let w of move(u,p(i)))W.add(2*w+tag);
      if(i>=15&&!tag)for(let y=0;y<5;y++)for(let w of move(u,2**y))W.add(2*w+1);
    }
    A=W;
  }
  if(!cycle)throw Error('no six-column period');
  return {cycle,phase_sizes:history.slice(cycle[0]).map(v=>v.size),phases,far:B.size};
}
console.log(JSON.stringify(replay()));
