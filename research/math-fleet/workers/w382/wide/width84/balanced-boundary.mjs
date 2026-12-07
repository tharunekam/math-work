import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {maskCapacities} from '../../census/catalogue_search.mjs';

function makeCapacity23() {
  const width = 23, size = 2 ** width;
  const cap = new Uint8Array(size);
  for (let w = 1; w < size; w++) {
    let legal = true;
    for (let d = 1; 3*d < width; d++) {
      if (w & (w >>> d) & (w >>> (2*d)) & (w >>> (3*d))) { legal = false; break; }
    }
    if (legal) {
      let x = w, p = 0;
      while (x) { x &= x-1; p++; }
      cap[w] = p;
    }
  }
  for (let b = 1; b < size; b *= 2) {
    for (let low = 0; low < size; low += 2*b) {
      for (let j = low+b; j < low+2*b; j++) if (cap[j-b] > cap[j]) cap[j] = cap[j-b];
    }
  }
  return cap;
}

/** Remove fixed boundary literals from each progression and propagate forced absences. */
function boundaryState(a, b) {
  const yes = new Set(), no = new Set();
  for (let j = 0; j < 6; j++) {
    ((a >>> j) & 1 ? yes : no).add(j);
    ((b >>> j) & 1 ? yes : no).add(89-j);
  }
  const rows = [];
  for (let d = 1; 3*d < 90; d++) {
    for (let first = 0; first+3*d < 90; first++) {
      const points = [first, first+d, first+2*d, first+3*d];
      if (points.some(point => no.has(point))) continue;
      const rest = points.filter(point => !yes.has(point));
      if (rest.length === 0) throw Error('the fixed exterior contains a progression');
      rows.push(rest);
    }
  }
  for (const row of rows) if (row.length === 1) no.add(row[0]);
  return {
    yes: [...yes].sort((i,j) => i-j),
    no: [...no].sort((i,j) => i-j),
    edges: rows.filter(row => row.every(point => !no.has(point))),
  };
}

/** Search physical boards with a specified exterior and at least 21 points in each half. */
function searchBoundary(cap, a, b, leftTarget, rightTarget, interior, maxNodes=Infinity) {
  const state = boundaryState(a, b);
  const cut = interior ? [6,26,45,65,84] : [0,23,45,68,90];
  const group = p => p<cut[1]?0:p<45?1:p<cut[3]?2:3;
  const inside = p => cut[0]<=p && p<cut[4];
  const outside = state.yes.filter(p=>!inside(p));
  const needL = leftTarget - outside.filter(p=>p<45).length;
  const needR = rightTarget - outside.filter(p=>p>=45).length;
  if (needL < 0 || needR < 0) throw Error('target falls below the fixed exterior');
  const pick = p => 1 << (p-cut[group(p)]);
  const selected = [0,0,0,0], open = cut.slice(0,4).map((start,i)=>2**(cut[i+1]-start)-1), qty = [0,0,0,0];
  for (const p of state.yes.filter(inside)) { const g = group(p); selected[g] |= pick(p); open[g] &= ~pick(p); qty[g]++; }
  for (const p of state.no.filter(inside)) open[group(p)] &= ~pick(p);
  // On visiting the next-to-last undecided point of a row, its last point is forced off
  // precisely when all earlier points were selected. Fixed selections are already removed.
  const by = Array.from({length:90},()=>[]);
  for (const edge of state.edges) {
    if (edge.length < 2) throw Error('unprocessed singleton');
    const req = [0,0,0,0], ban = [0,0,0,0], last = edge.at(-1), j=edge.at(-2);
    for (const p of edge.slice(0,-2)) req[group(p)] |= pick(p);
    ban[group(last)] |= pick(last);
    by[j].push([...req,...ban]);
  }
  let nodes=0,leftLeaves=0,found=null,limited=false;
  const room=(filled,avail,pop)=>Math.min(cap[avail],cap[filled|avail]-pop);
  function visit(y0,y1,y2,y3,f0,f1,f2,f3,p0,p1,p2,p3) {
    nodes++;
    if(nodes>maxNodes){limited=true;return}
    // Bound additional choices both inside the open mask and inside its union with the chosen mask.
    const l=p0+p1,r=p2+p3;
    if(l+room(y0,f0,p0)+room(y1,f1,p1)<needL ||
       r+room(y2,f2,p2)+room(y3,f3,p3)<needR) return;
    if(l===needL&&r===needR){found=[y0,y1,y2,y3];return}
    if(l===needL){if(f0||f1)leftLeaves++;f0=0;f1=0;}
    if(r===needR){f2=0;f3=0;}
    const g=f0?0:f1?1:f2?2:3, free=g===0?f0:g===1?f1:g===2?f2:f3;
    const bit=free&-free;
    if(!bit)throw Error('no branch variable');
    if(g===0)f0^=bit;else if(g===1)f1^=bit;else if(g===2)f2^=bit;else f3^=bit;
    visit(y0,y1,y2,y3,f0,f1,f2,f3,p0,p1,p2,p3);
    if(found||limited)return;
    const site=cut[g]+31-Math.clz32(bit);
    for(const [u,v,w,x,h,i,j,k] of by[site]) {
      if((u&y0)===u&&(v&y1)===v&&(w&y2)===w&&(x&y3)===x){
        f0&=~h;f1&=~i;f2&=~j;f3&=~k;
      }
    }
    if(g===0){y0|=bit;p0++;}else if(g===1){y1|=bit;p1++;}
    else if(g===2){y2|=bit;p2++;}else{y3|=bit;p3++;}
    visit(y0,y1,y2,y3,f0,f1,f2,f3,p0,p1,p2,p3);
  }
  visit(...selected,...open,...qty);
  if (found) {
    const sites = new Set(outside);
    for (let g=0; g<4; g++) for (let p=cut[g]; p<cut[g+1]; p++) {
      if (found[g] & pick(p)) sites.add(p);
    }
    if (state.yes.some(p=>!sites.has(p)) || state.no.some(p=>sites.has(p)) ||
        [...sites].filter(p=>p<45).length !== leftTarget || sites.size !== leftTarget+rightTarget) {
      throw Error('witness does not match its boundary or population');
    }
    for (let d=1; 3*d<90; d++) for (let p=0; p+3*d<90; p++) {
      if ([0,1,2,3].every(k=>sites.has(p+k*d))) throw Error('witness contains a progression');
    }
    found = [...sites].sort((i,j)=>i-j);
  }
  return {a,b,leftTarget,rightTarget,nodes,leftLeaves,found,complete:!limited};
}

const expected = JSON.parse(readFileSync(new URL('balanced-boundary.json', import.meta.url), 'utf8'));
const interior = process.argv[2] === 'interior';
if (!interior && process.argv[2] !== 'whole') throw Error('supply geometry: interior or whole');
const capacity = interior ? maskCapacities(20) : makeCapacity23();
const records = interior ? expected.interior : expected.whole;
for (const row of records) {
  const check = searchBoundary(capacity, row.a, row.b, row.leftTarget, row.rightTarget, interior);
  assert.deepEqual(check, row);
  assert.ok(check.complete && check.found === null);
  const control = searchBoundary(capacity, row.a, row.b, 13, 13, interior);
  assert.equal(control.found.length, 26);
  console.log(JSON.stringify(check));
}
