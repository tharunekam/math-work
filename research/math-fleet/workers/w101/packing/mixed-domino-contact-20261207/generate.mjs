// Recover integer oblong tilings from coordinate contacts of tiled squares.
// Run with Node 20+: node generate.mjs [first-index] [last-index] > anchors.json
import { readFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';

function contactIndices(tiles, axis, mode) {
  const edges = [];
  for (const tile of tiles) {
    const offset = tile[1 + axis], start = tile[2 - axis];
    const length = tile[3 + axis], span = tile[4 - axis];
    edges.push([offset, start, start + span], [offset + length, start, start + span]);
  }
  const border = Math.max(...edges.map(edge => edge[0]));
  const parents = edges.map((_, i) => i);
  function find(i) {
    while (parents[i] !== i) {
      parents[i] = parents[parents[i]];
      i = parents[i];
    }
    return i;
  }
  for (let i = 0; i < edges.length; ++i) {
    const [x, start, end] = edges[i];
    for (let j = 0; j < i; ++j) {
      const [sameX, otherStart, otherEnd] = edges[j];
      if (x !== sameX) continue;
      const overlap = Math.min(end, otherEnd) - Math.max(start, otherStart);
      if (x === 0 || x === border || mode === 0 || overlap > 0 || (mode === 1 && overlap === 0))
        parents[find(i)] = find(j);
    }
  }
  const reps = [...new Set(edges.map((_, i) => find(i)))];
  reps.sort((a,b) => edges[a][0] - edges[b][0] || a - b);
  return [edges.map((_, i) => reps.indexOf(find(i))), reps.length];
}

function topology(tiles, modeX, modeY) {
  const [xs, nx] = contactIndices(tiles, 0, modeX), [ys, ny] = contactIndices(tiles, 1, modeY);
  const count = nx + ny - 3, side = count - 1;
  function index(axis, ordinal) {
    if (!ordinal) return -1;
    if (ordinal === (axis ? ny : nx) - 1) return side;
    return (axis ? nx - 2 : 0) + ordinal - 1;
  }
  const panels = tiles.map((tile, i) => [
    index(0, xs[2*i]), index(0, xs[2*i+1]), index(1, ys[2*i]), index(1, ys[2*i+1]),
    tile[3] > tile[4] ? 1 : 2
  ]);
  return [panels, count];
}

function equations(panels, count, singles, flipped) {
  // Unknowns are the variable internal x/y cut coordinates and the common side.
  // Every ordinary panel has an independent right-hand sign representing w-h.
  const rows = [], pivots = [];
  for (let i=0; i<panels.length; ++i) {
    const [l,r,b,t,orientation] = panels[i], single = singles.indexOf(i);
    const horizontal = (flipped.includes(i) ? 3 - orientation : orientation) === 1;
    const aw = single >= 0 || horizontal ? 1 : 2, ah = single >= 0 || !horizontal ? 1 : 2;
    const row = new Float64Array(count + singles.length);
    for (const [j,a] of [[l,-aw],[r,aw],[b,ah],[t,-ah]]) if (j>=0) row[j] += a;
    if (single>=0) row[count+single] = 1;
    rows.push(row);
  }
  let rank=0, free=-1;
  for (let i=0; i<count; ++i) {
    let pivot=rank;
    for (let j=rank+1; j<rows.length; ++j)
      if (Math.abs(rows[j][i])>Math.abs(rows[pivot][i])) pivot=j;
    if (pivot>=rows.length || Math.abs(rows[pivot][i])<1e-9) {
      // Only supported parameter is the outer side.
      if (free>=0 || i!==count-1) return;
      free=i;
      continue;
    }
    [rows[rank],rows[pivot]]=[rows[pivot],rows[rank]];
    const row=rows[rank], scale=row[i];
    for (let j=i; j<row.length; ++j) row[j]/=scale;
    for (let k=0; k<rows.length; ++k) {
      if (k===rank) continue;
      const weight=rows[k][i];
      if (Math.abs(weight)<1e-10) continue;
      for (let j=i; j<row.length; ++j) rows[k][j]-=weight*row[j];
    }
    pivots.push(i);
    ++rank;
  }
  return {rows, rank, pivots, free};
}

function makeBoard(panels, singles, flipped, values, limit) {
  const side=values.at(-1), tiles=[];
  if (!Number.isInteger(side) || side<2 || side>1000 || side%2) return;
  if (values.some(value=>!Number.isInteger(value) || value<0 || value>side)) return;
  const at = i => i<0 ? 0 : values[i];
  let mask=0n, area=0;
  function tile(k,x,y,w,h) {
    if (k<1 || k>limit || Math.min(w,h)!==k || Math.max(w,h)!==k+1 ||
        x<0 || y<0 || x+w>side || y+h>side) return false;
    const bit=1n<<BigInt(k-1);
    if (mask&bit) return false;
    for (const [,X,Y,W,H] of tiles)
      if (x<X+W && X<x+w && y<Y+H && Y<y+h) return false;
    mask|=bit;
    area+=w*h;
    tiles.push([k,x,y,w,h]);
    return true;
  }
  for (let i=0; i<panels.length; ++i) {
    const [l,r,b,t,orientation]=panels[i];
    const x=at(l), y=at(b), w=at(r)-x, h=at(t)-y, d=Math.min(w,h);
    if (d<1) return;
    if (singles.includes(i)) {
      if (!tile(d,x,y,w,h)) return;
      continue;
    }
    const horizontal=(flipped.includes(i) ? 3-orientation : orientation)===1;
    if (horizontal ? w!==2*h : h!==2*w) return;
    if (d===1) {
      if (!tile(d,x,y,w,h)) return;
    } else if (horizontal) {
      if (!tile(d-1,x,y,d-1,d) || !tile(d,x+d-1,y,d+1,d)) return;
    } else if (!tile(d-1,x,y,d,d-1) || !tile(d,x,y+d-1,d,d+1)) return;
  }
  if (area===side*side) return [mask.toString(16),side,tiles];
}

function* subsets(n, size, blocked=[], start=0, path=[]) {
  if (size===0) {
    yield path;
    return;
  }
  for (let i=start; i<=n-size; ++i)
    if (!blocked.includes(i)) yield* subsets(n,size-1,blocked,i+1,[...path,i]);
}

export function generate(seed, options={}) {
  const {singleCounts=[3,4,5,6], flipCounts=[0,1], labelLimit=160,
         sides=Array.from({length:360},(_,i)=>2*i+2), sideFilter=null}=options;
  const [name,tiles]=seed, anchors=new Map(), forms=new Map();
  for (const [x,y] of [[0,0],[1,1],[2,1],[1,2],[2,2]]) {
    const model=topology(tiles,x,y);
    forms.set(JSON.stringify(model),model);
  }
  let tested=0;
  for (const [panels,count] of forms.values()) for (const number of singleCounts)
    for (const singles of subsets(tiles.length,number)) for (const flips of flipCounts)
      for (const flipped of subsets(tiles.length,flips,singles)) {
        ++tested;
        const system=equations(panels,count,singles,flipped);
        if (!system) continue;
        const {rows,rank,pivots,free}=system;
        for (let signs=0; signs<2**singles.length; ++signs) {
          const rhs=rows.map(row=>singles.reduce((sum,_,j)=>
            sum+row[count+j]*((signs & (1<<j)) ? 1 : -1),0));
          if (rhs.slice(rank).some(x=>Math.abs(x)>1e-6)) continue;
          for (const length of free>=0 ? sides : [0]) {
            const values=new Array(count);
            if (free>=0) values[free]=length;
            let integral=true;
            for (let i=0; i<rank; ++i) {
              const value=rhs[i]-(free>=0 ? rows[i][free]*length : 0);
              if (Math.abs(value-Math.round(value))>1e-6) {integral=false; break;}
              values[pivots[i]]=Math.round(value);
            }
            if (!integral || (sideFilter && !sideFilter.has(values.at(-1)))) continue;
            const board=makeBoard(panels,singles,flipped,values,labelLimit);
            if (board && !anchors.has(board[0])) anchors.set(board[0],board);
          }
        }
      }
  return {name,tested,boards:[...anchors.values()]};
}

if (typeof process!=='undefined' && process.argv[1]===fileURLToPath(import.meta.url)) {
  const seeds=JSON.parse(readFileSync(new URL('templates.json',import.meta.url),'utf8'));
  const start=Number(process.argv[2]??0), end=Number(process.argv[3]??seeds.length);
  const output=new Map(), families=[];
  for (const seed of seeds.slice(start,end)) {
    const {name,tested,boards}=generate(seed);
    families.push([name,tested,boards.length]);
    for (const row of boards) output.set(row[0],row);
  }
  console.log(JSON.stringify({families,boards:[...output.values()]}));
}
