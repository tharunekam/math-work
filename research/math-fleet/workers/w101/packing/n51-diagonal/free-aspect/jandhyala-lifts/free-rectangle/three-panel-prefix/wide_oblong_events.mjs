/** Exact integer row-event search for a square tiled by distinct oblongs.
 * Remaining labels use an exact JS integer and two independent half masks.
 * This keeps labels 32 and above distinct. All first rows are numbered in
 * ascending label order, shorter width first; diagonal reflection fixes the
 * largest oblong's shorter side horizontally. */
export function wideEvents(side, labels, options = {}) {
  const ks = [...labels].sort((a,b) => a-b);
  const n = ks.length, half = Math.floor(n/2), base = 2**half;
  const first = options.first ?? 0, limit = options.limit ?? Infinity;
  const span = options.span ?? Infinity;
  if (!Number.isSafeInteger(side) || side < 1 || n > 38 || n === 0 ||
      new Set(ks).size !== n || ks.some(k => !Number.isSafeInteger(k) || k < 1 || k+1 > side) ||
      ks.reduce((a,k) => a+k*(k+1),0) !== side*side) throw Error("invalid square inventory");
  if (!Number.isSafeInteger(first) || first < 0 ||
      ![span,limit].every(x => x === Infinity || Number.isSafeInteger(x) && x >= 0)) {
    throw Error("invalid search range");
  }
  const bits = ks.map((_,i) => 2**i), full = 2**n-1;
  function has(mask,i) {
    return i < half ? !!(mask & bits[i]) : !!(Math.floor(mask/base) & (1 << (i-half)));
  }
  const widthLimit = (2n << BigInt(side))-1n;
  function widths(start,end,reverse) {
    const rows = new Array(2**(end-start));
    rows[0] = reverse ? 1n << BigInt(side) : 1n;
    for(let m=1;m<rows.length;m++) {
      const b=m&-m, i=start+31-Math.clz32(b), k=BigInt(ks[i]), old=rows[m-b];
      const shift = reverse ? old >> k : old << k;
      const turn = i === n-1 ? 0n : reverse ? old >> (k+1n) : old << (k+1n);
      rows[m] = (old|shift|turn) & widthLimit;
    }
    return rows;
  }
  const low = widths(0,half,false), high = widths(half,n,true);
  function can(mask,gap) {
    return !!(low[mask%base] & (high[Math.floor(mask/base)] >> BigInt(side-gap)));
  }
  const counts = Array.from({length:n+1},() => new Float64Array(side+1));
  counts[n][0]=1;
  for(let i=n-1;i>=0;i--) for(let gap=0;gap<=side;gap++) {
    let v=counts[i+1][gap];
    if(ks[i]<=gap) v+=counts[i+1][gap-ks[i]];
    if(i<n-1 && ks[i]+1<=gap) v+=counts[i+1][gap-ks[i]-1];
    if(!Number.isSafeInteger(v)) throw Error("first-row count exceeds exact integer range");
    counts[i][gap]=v;
  }
  const ends = new Int32Array(side+1), trace=[], dead = new Set();
  let visits=0, complete=0, geometricNodes=0, rootsExhausted=0, ordinal=0, cutoff=false, solution=null;
  function event(y,remaining) {
    if(visits === limit) {cutoff=true;return;}
    visits++;
    let next=y+1;
    while(next<side && !ends[next]) next++;
    if(next===side) {
      if(remaining || ends[side]!==side) return;
      complete++;
      const recovered=recoverWide(side,trace);
      geometricNodes+=recovered.visits;
      solution=recovered.tiles;
      return;
    }
    if(!remaining) return;
    for(let i=n-1;i>=0;i--) if(has(remaining,i)) {
      if(ks[i]>side-next) return;
      break;
    }
    let gap=0, key=remaining+":"+next+":";
    for(let j=next;j<=side;j++) if(ends[j]) {
      gap+=ends[j];
      if(j<side && !can(remaining,gap)) return;
      key+=j+","+ends[j]+"/";
    }
    if(dead.has(key)) return;
    const before=complete;
    fill(next,ends[next],remaining,0);
    if(!cutoff && !solution && complete===before && dead.size<300000) dead.add(key);
  }
  function fill(y,gap,remaining,i0) {
    if(!gap) {event(y,remaining);return;}
    const selectable = remaining-(remaining%(2**i0));
    if(!can(selectable,gap)) return;
    for(let i=i0;i<n && ks[i]<=gap;i++) {
      if(!has(remaining,i)) continue;
      const k=ks[i];
      for(let turn=0;turn<=Number(i!==n-1);turn++) {
        const w=k+turn, h=k+1-turn;
        if(w>gap || y+h>side) continue;
        ends[y+h]+=w; trace.push([k,y,w,h]);
        fill(y,gap-w,remaining-bits[i],i+1);
        trace.pop(); ends[y+h]-=w;
        if(solution || cutoff) return;
      }
    }
  }
  let bulkRows=0, bottomNodes=0;
  // No unchosen first-row oblong can end before the next candidate's shorter
  // side. At each already settled height the vacated width must be a sum of
  // widths of some tiles outside the selected part of the bottom row.
  function possibleInitialGaps(i0, remaining) {
    if(i0===0) return true;
    const until = i0===n ? side : ks[i0];
    let width=0;
    for(let y=1;y<until;y++) if(ends[y]) {
      width+=ends[y];
      if(!can(remaining,width)) return false;
    }
    return true;
  }
  function firstRows(i0,gap,remaining) {
    if(ordinal>=first+span || solution || cutoff) return;
    bottomNodes++;
    if(options.batchFirst!==false && !possibleInitialGaps(i0,remaining)) {
      const next=ordinal+counts[i0][gap];
      const covered=Math.max(0,Math.min(next,first+span)-Math.max(ordinal,first));
      rootsExhausted+=covered; bulkRows+=covered; ordinal=next;
      return;
    }
    if(!gap) {
      ordinal++;
      event(0,remaining);
      if(!cutoff && !solution) rootsExhausted++;
      return;
    }
    for(let i=i0;i<n && ks[i]<=gap;i++) for(let turn=0;turn<=Number(i!==n-1);turn++) {
      const w=ks[i]+turn, h=ks[i]+1-turn;
      if(w>gap) continue;
      const size=counts[i+1][gap-w];
      if(!size) continue;
      if(ordinal+size<=first) {ordinal+=size;continue;}
      if(ordinal>=first+span) return;
      trace.push([ks[i],0,w,h]); ends[h]+=w;
      firstRows(i+1,gap-w,remaining-bits[i]);
      trace.pop(); ends[h]-=w;
      if(solution || cutoff) return;
    }
  }
  firstRows(0,side,full);
  const total=counts[0][side];
  return {side,labels:n,first,total,rootsExhausted,next:first+rootsExhausted,
    status:solution?"witness":cutoff?"partial":"range exhausted",visits,
    bottomNodes,bulkRows,completeSchedules:complete,geometricNodes,solution};
}

/** Place the rectangles of a complete vertical schedule in the lowest
 * leftmost uncovered cell. The skyline and the remaining labels completely
 * determine the unused horizontal positions. */
export function recoverWide(side,schedule) {
  const n=schedule.length, cols=new Uint16Array(side), used=new Uint8Array(n), tiles=[], dead=new Set();
  let visits=0;
  function go() {
    visits++;
    if(tiles.length===n) return cols.every(h=>h===side);
    let x=0,y=side;
    for(let j=0;j<side;j++) if(cols[j]<y) {y=cols[j];x=j;}
    let end=x;
    while(end<side && cols[end]===y) end++;
    const key=String.fromCharCode(...used)+":"+String.fromCharCode(...cols);
    if(dead.has(key)) return false;
    for(let i=0;i<n;i++) {
      const [k,start,w,h]=schedule[i];
      if(used[i] || start!==y || x+w>end || y+h>side) continue;
      used[i]=1; cols.fill(y+h,x,x+w);tiles.push([k,x,y,w,h]);
      if(go()) return true;
      tiles.pop(); cols.fill(y,x,x+w);used[i]=0;
    }
    if(dead.size<300000) dead.add(key);
    return false;
  }
  return {tiles:go()?tiles.slice():null,visits};
}
