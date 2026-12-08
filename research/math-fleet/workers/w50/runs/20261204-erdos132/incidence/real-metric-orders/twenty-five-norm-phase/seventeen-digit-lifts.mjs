// Ring and tangent lift tests for 17 distinct digits and eight actual distances.
const mod = (x, m) => (x % m + m) % m;
const points = Array.from({length: 625}, (_, i) => i);
function digits(point) {
  const x = point % 25, y = Math.floor(point / 25);
  return [x % 5, y % 5, Math.floor(x / 5), Math.floor(y / 5)];
}
const decoded = points.map(digits);
function build(mode) {
  function label(a, b) {
    const [x,y,u,v] = decoded[a], [X,Y,U,V] = decoded[b];
    const dx = x-X, dy = y-Y, norm = dx*dx + 2*dy*dy;
    if (mode === 'tangent') return mod(norm,5) + 5*mod(2*dx*(u-U)+4*dy*(v-V),5);
    return mod((dx+5*(u-U))**2+2*(dy+5*(v-V))**2,25);
  }
  return points.map(i => Uint8Array.from(points, j => label(i,j)));
}
function search(table, mode, palette, condition, stats) {
  const allowed = new Set(palette);
  const v = points.filter(x => allowed.has(table[0][x]) && allowed.has(table[1][x]));
  const bits = v.map((_,i) => 1n << BigInt(i));
  const neighbors = v.map(() => 0n);
  for (let i=0;i<v.length;i++) for (let j=0;j<i;j++) if (allowed.has(table[v[i]][v[j]])) {
    neighbors[i] |= bits[j]; neighbors[j] |= bits[i];
  }
  const index = new Map(bits.map((b,i) => [b,i]));
  const chosen = [0,1];
  function triangleAt(x) {
    for (let i=0;i<chosen.length;i++) for (let j=0;j<i;j++) {
      const a=chosen[i], b=chosen[j], h=table[a][x];
      if (table[b][x]===h && table[a][b]===h) return true;
    }
    return false;
  }
  function complete(mask, need) {
    stats.nodes++;
    if (!need) return [...chosen];
    const order=[], bounds=[];
    let rest=mask, colors=0;
    while (rest) {
      colors++;
      let independent=rest;
      while (independent) {
        const bit=independent & -independent, i=index.get(bit);
        order.push(i); bounds.push(colors); rest ^= bit;
        independent=(independent ^ bit) & ~neighbors[i];
      }
    }
    for (let j=order.length-1;j>=0;j--) {
      if (bounds[j]<need) return null;
      const i=order[j], x=v[i];
      mask ^= bits[i];
      if (condition==='noTriangle' && triangleAt(x)) continue;
      chosen.push(x);
      const found=complete(mask & neighbors[i],need-1);
      if (found) return found;
      chosen.pop();
    }
    return null;
  }
  let mask=(1n<<BigInt(v.length))-1n;
  if (mode==='ring') return complete(mask,15);
  for (let i=0;i<v.length;i++) {
    const [,y,u,w]=decoded[v[i]];
    if (!u&&!w) continue;
    mask ^= bits[i];
    chosen.push(v[i]);
    let remaining=mask & neighbors[i];
    if (condition!=='nonaffine' || y===0) {
      const found=complete(remaining,14);
      if (found) return found;
    } else {
      // This moved point fixes the only candidate for the two slopes.
      for (let j=0;j<v.length;j++) if (remaining & bits[j]) {
        const [,Y,U,W]=decoded[v[j]];
        if (!mod(y*U-Y*u,5) && !mod(y*W-Y*w,5)) continue;
        remaining ^= bits[j]; chosen.push(v[j]);
        const found=complete(remaining & neighbors[j],13);
        if (found) return found;
        chosen.pop();
      }
    }
    chosen.pop();
  }
  return null;
}
function run(mode) {
  const table=build(mode), options=[];
  for(let h=1;h<=4;h++) {
    const pairs=[];
    for(let a=0;a<5;a++) for(let b=a+1;b<5;b++)
      if(h!==1||a===0) pairs.push([h+5*a,h+5*b]);
    options.push(pairs);
  }
  const broad={palettes:0,nodes:0}, survivors=[];
  for(const a of options[0]) for(const b of options[1])
    for(const c of options[2]) for(const d of options[3]) {
      const palette=[...a,...b,...c,...d]; broad.palettes++;
      const points=search(table,mode,palette,'any',broad);
      if (points) survivors.push({palette,points});
    }
  const isolation=survivors.every(({palette:p},i)=>survivors.every(({palette:q},j)=>
    i===j || [0,2,4,6].filter(k=>p[k]!==q[k]||p[k+1]!==q[k+1]).length>=2));
  const refined={mode:mode==='ring'?'noTriangle':'nonaffine',palettes:0,nodes:0,survivors:0};
  for (const {palette,points:sample} of survivors) {
    // Positive control: checks all pairs for a witnessed unrestricted clique.
    const seen=new Set();
    for(let i=0;i<sample.length;i++) for(let j=0;j<i;j++) seen.add(table[sample[i]][sample[j]]);
    if(sample.length!==17 || seen.size!==8 || [...seen].some(h=>!palette.includes(h)))
      throw Error('bad positive control');
    refined.palettes++;
    if (search(table,mode,palette,refined.mode,refined)) refined.survivors++;
  }
  if (broad.palettes!==4000 || survivors.length!==8 || !isolation || refined.survivors)
    throw Error('unexpected screen result');
  return {mode,broad,feasible:survivors,isolation,refined};
}
console.log(JSON.stringify(['ring','tangent'].map(run),null,2));
