// Exact rectangular anchor sectors for the four corners of a V-pentomino board.
// Edge masks encode two seam columns or rows. The remaining mask records
// the four shared central cells. minimumInsideNine may be zero on side 17.
function streamSector(rx, cy, cap, minimumInsideNine, receive) {
  const w = cy + 2,
    req = (1 << cy) - 1,
    used = new Uint32Array(rx + 2),
    ways = Array.from({
      length: rx * cy
    }, () => []),
    extra = [],
    fringe = [];
  for (let x = 0; x < rx; x++)
    for (let y = 0; y < cy; y++)
      for (const a of [0, 2])
        for (const b of [0, 2]) {
          const m = 1 << (y + b),
            rows = [m, m, m];
          rows[a] = 7 << y;
          const t = [x, ...rows];
          let seen = false;
          for (let i = 0; i < 3 && x + i < rx; i++)
            for (let j = y; j < Math.min(cy, y + 3); j++)
              if (rows[i] & (1 << j)) {
                ways[(x + i) * cy + j].push(t);
                seen = true
              }
          if (!seen) extra.push(t)
        }
  for (let i = 0; i <= cy; i++) fringe.push([rx, i]);
  for (let i = 0; i < rx; i++) fringe.push([i, cy]);
  const free = t => !(used[t[0]] & t[1] || used[t[0] + 1] & t[2] || used[t[0] + 2] & t[3]);
  const put = t => {
    for (let i = 0; i < 3; i++) used[t[0] + i] ^= t[i + 1]
  };

  let nodes = 0,
    solutions = 0;

  function save() {
    const v=(used[rx]&req)+2**cy*(used[rx+1]&req);
    let h=0;
    for(let x=0;x<rx;x++){
      if(used[x]&(1<<cy)) h+=2**x;
      if(used[x]&(1<<(cy+1))) h+=2**(rx+x);
    }
    receive(h,v);
    solutions++;
  }

  function extras(i, need, local) {
    if (need === 0) {
      if (local >= minimumInsideNine) save();
      return
    }
    if (i === fringe.length || need > fringe.length - i || need + local < minimumInsideNine) return;
    extras(i + 1, need, local);
    const [x, y] = fringe[i], bit = 1 << y;
    if (!(used[x] & bit)) {
      used[x] ^= bit;
      extras(i + 1, need - 1, local + (x < 9 && y < 9 ? 1 : 0));
      used[x] ^= bit
    }
  }

  function terminal(i, need, local) {
    if (i === extra.length) {
      extras(0, need, local);
      return
    }
    terminal(i + 1, need, local);
    const t = extra[i];
    if (free(t)) {
      put(t);
      terminal(i + 1, need, local);
      put(t)
    }
  }

  function visit(need, local) {
    nodes++;
    if (need + local < minimumInsideNine) return;
    let sel = null,
      where = -1;
    for (let x = 0; x < rx; x++) {
      let missing = req & ~used[x];
      while (missing) {
        const y = 31 - Math.clz32(missing & -missing);
        missing &= missing - 1;
        const choices = [];
        for (const t of ways[x * cy + y])
          if (free(t)) {
            choices.push(t);
            if (sel && choices.length >= sel.length) break
          } if (!sel || choices.length < sel.length) {
          sel = choices;
          where = x * cy + y
        }
        if (!sel.length) break
      }
      if (sel && !sel.length) break
    }
    if (where < 0) {
      terminal(0, need, local);
      return
    }
    for (const t of sel) {
      put(t);
      visit(need, local);
      put(t)
    }
    if (need) {
      const x = Math.floor(where / cy),
        y = where % cy,
        v = 1 << y;
      used[x] ^= v;
      visit(need - 1, local + (x < 9 && y < 9 ? 1 : 0));
      used[x] ^= v
    }
  }
  visit(cap, 0);
  return {
    rx,
    cy,
    cap,
    nodes,
    solutions,
    fronts: null
  }
}

function squareCharge(n,scale,target,iterations=8) {
  const width=n/2-1,base=2**width,P=new Map(),rounds=[];
  const mate=q=>{let c=base*base-1-q;return (c%base)*base+Math.floor(c/base)};
  const good=q=>{const z=Math.floor(q/base);return (z&7)!==3 && (z&15)!==6;};
  let lower=0;
  for(let round=0;round<iterations;round++){
    let changes=0,maximum=lower;
    for(const v of P.values())maximum=Math.max(maximum,v);
    const generic=maximum+target-4*scale;
    if(generic>lower){lower=generic;changes++;}
    const rows=[];
    for(const k of [2,3]){
      let eligible=0;
      const report=streamSector(width,width,k,2,(h,v)=>{
        const out=mate(h);if(!good(out)||!good(mate(v)))return;
        eligible++;const required=Math.max(P.get(v)??0,lower)+target-scale*k;
        if(required>Math.max(lower,P.get(out)??0)){P.set(out,required);changes++;}
      });rows.push({k,nodes:report.nodes,terminals:report.solutions,eligible});
    }
    rounds.push({round,changes,active:P.size,lower,rows});
    if(!changes){
      const values=[...P.entries()].filter(z=>z[1]!==lower).sort((a,b)=>a[0]-b[0]);
      const max=values.reduce((m,v)=>Math.max(m,v[1]),lower);
      if(max+target>(4*scale)+lower)throw Error('high-quota inequality');
      return {n,scale,target,width,lower,max,values,rounds};
    }
    if(lower>30)break;
  }
  return {n,width,scale,target,failed:true,rounds};
}
export {streamSector,squareCharge};
