export function recoverCoordinates(input, trail, nodeLimit=Infinity) {
  const {width, height, labels} = input;
  const usedLabels = new Set(), starts = new Map(), columnRise = new Float64Array(width + 1);
  for (const [x, codes] of trail) {
    if (!Number.isInteger(x) || x < 0 || x >= width) throw Error("Invalid strip origin");
    const entries = starts.get(x) || [];
    for (const code of codes) {
      const index=code >> 1, k=labels[index];
      if (!Number.isSafeInteger(code) || code < 0 || k === undefined || usedLabels.has(index))
        throw Error("Invalid oriented label");
      usedLabels.add(index);
      const dx = k + (code & 1), dy = k + 1 - (code & 1);
      if (x + dx > width) throw Error("Tile extends beyond the right edge");
      entries.push({k, x, dx, dy});
      columnRise[x] += dy;
      columnRise[x + dx] -= dy;
    }
    starts.set(x, entries);
  }
  if (usedLabels.size !== labels.length) throw Error("Missing labels");
  let total = 0;
  for (let x = 0; x < width; x++) {
    total += columnRise[x];
    if (total !== height) throw Error("Inconsistent strip height");
  }

  const events = [...starts].sort(([x], [y]) => x - y), result = [];
  let nodes = 0, deferred = false;
  function event(index, previous) {
    if (index === events.length) return true;
    const [x, newcomers] = events[index];
    const live = previous.filter(tile => tile.x + tile.dx > x).sort((a,b) => a.y-b.y);
    const gaps = [];
    let y = 0;
    for (const old of live) {
      if (old.y < y) throw Error("Overlapping fixed offsets");
      if (old.y > y) gaps.push([y,old.y]);
      y = old.y + old.dy;
    }
    if (y < height) gaps.push([y,height]);
    function fill(gap, bottom, available) {
      if (++nodes > nodeLimit) { deferred = true; return false; }
      if (gap === gaps.length) return !available.length && event(index+1, live);
      const upper = gaps[gap][1];
      if (bottom === upper) return fill(gap+1,gaps[gap+1]?.[0]??0,available);
      for (let j=0; j<available.length; j++) {
        const tile = available[j];
        if (tile.dy > upper-bottom) continue;
        const placed = {...tile,y:bottom}, rest = available.slice();
        rest.splice(j,1);
        live.push(placed);
        result.push(placed);
        if (fill(gap,bottom+tile.dy,rest)) return true;
        result.pop();
        live.pop();
        if (deferred) return false;
      }
      return false;
    }
    return fill(0,gaps[0]?.[0]??0,newcomers);
  }
  const found=event(0,[]);
  return {status:found?"realized":deferred?"deferred":"impossible",nodes,
    tiles:found?result.map(t=>[t.k,t.x,t.y,t.dx,t.dy]):[]};
}

export function projectionFromBand(band) {
  const labels=band.tiles.map(t=>t[0]).sort((a,b)=>a-b);
  const starts=new Map();
  for(const [k,x,,dx] of band.tiles) {
    if(!starts.has(x))starts.set(x,[]);
    starts.get(x).push(2*labels.indexOf(k)+dx-k);
  }
  return {input:{width:band.width,height:band.height,labels},trail:[...starts].map(([x,codes])=>[x,codes.sort((a,b)=>a-b)])};
}

export function raster(width,height,labels,tiles) {
  const board=new Uint8Array(width*height), wanted=new Set(labels);
  for(const [k,x,y,dx,dy] of tiles) {
    if(!wanted.delete(k)||![k,x,y,dx,dy].every(Number.isSafeInteger)||x<0||y<0||
       x+dx>width||y+dy>height||Math.min(dx,dy)!==k||Math.max(dx,dy)!==k+1)throw Error("Invalid coordinates");
    for(let j=y;j<y+dy;j++)for(let i=x;i<x+dx;i++)if(board[j*width+i]++)throw Error("Overlapping cells");
  }
  if(wanted.size||!board.every(v=>v===1))throw Error("Uncovered cells or omitted label");
  return board.length;
}
