'use strict';

// Run with node verify_difference_transfer_graph.js.
function check(condition, label) {
  if (!condition) throw new Error(label);
}
function isB3(row) {
  const sums = new Set();
  for (let i = 0; i < row.length; ++i)
    for (let j = i; j < row.length; ++j)
      for (let k = j; k < row.length; ++k) {
        const sum = row[i] + row[j] + row[k];
        if (sums.has(sum)) return false;
        sums.add(sum);
      }
  return true;
}
const counts = {rows:0, oldPairs:0, genericTransfers:0, rectangles:0,
  singleton:0, edge:0, square:0, positiveTriples:0, mixed:0, primitive:0};
function verify(row) {
  check(isB3(row),'input is B3');
  ++counts.rows;
  const vertices = new Map();
  for (const a of row) for (const b of row) if (a !== b) {
    check(!vertices.has(a-b),'unique difference');
    vertices.set(a-b,[a,b]);
  }
  const D = [...vertices.keys()];
  const fibers = new Map();
  for (const x of D) for (const y of D) {
    const [a,b] = vertices.get(x), [c,d] = vertices.get(y);
    if (x !== y) {
      check(vertices.has(x-y) === (a === c || b === d),'old incidence');
      if (vertices.has(x-y)) {
        ++counts.oldPairs;
        check(!vertices.has(2*y-x),'old-step arithmetic progression');
      }
    }
    const t = x+y;
    if (t === 0 || vertices.has(t)) continue;
    if (!fibers.has(t)) fibers.set(t,[]);
    fibers.get(t).push(x);
  }
  for (const [t,F] of fibers) {
    const visited = new Set();
    for (const x of F) {
      ++counts.genericTransfers;
      const [a,b] = vertices.get(x), [c,d] = vertices.get(t-x);
      const corners = new Set([a-b,a-d,c-b,c-d]);
      const neighbors = F.filter(y=>vertices.has(x-y));
      check(neighbors.length <= 2 && neighbors.every(y=>corners.has(y)),'transfer cap');
      if (visited.has(x)) continue;
      ++counts.rectangles;
      ++counts[{1:'singleton',2:'edge',4:'square'}[corners.size]];
      const reached = new Set([x]), queue=[x];
      while (queue.length) {
        const v = queue.pop();
        for (const y of F) if (!reached.has(y) && vertices.has(v-y)) {
          reached.add(y); queue.push(y);
        }
      }
      check(reached.size === corners.size && [...corners].every(y=>reached.has(y)),
            'connected component is its exact rectangle');
      for (const y of reached) visited.add(y);
    }
  }
  const positive = D.filter(x=>x>0).sort((a,b)=>a-b);
  const even= new Set(row.filter((_,i)=>i%2===1));
  const shapes = new Map(), slot = new Map();
  const spanLimit=Math.min(768, row[row.length-1]-row[0]);
  function insertShape(x,y,z) {
    ++counts.positiveTriples;
    const u=y-x,v=z-x,old=[u,v,v-u].filter(d=>vertices.has(d)).length;
    const ports=[...vertices.get(x),...vertices.get(y),...vertices.get(z)];
    if (old === 3) {
      check((ports[0]===ports[2] && ports[2]===ports[4]) ||
            (ports[1]===ports[3] && ports[3]===ports[5]), 'all-old star');
    } else if (old > 0) {
      ++counts.mixed;
      const key=u+','+v;
      shapes.set(key,(shapes.get(key)||0)+1);
      check(shapes.get(key)<=4,'mixed shape cap');
    } else if (ports.every((a,i)=>even.has(a)===(i%2===0))) {
      ++counts.primitive;
      check(new Set(ports).size===6,'bipartite primitive sextet');
      ports.forEach((a,i)=>{
        const key=[u,v,i,a].join(',');
        slot.set(key,(slot.get(key)||0)+1);
        check(slot.get(key)<=2,'fixed-slot primitive marginal');
      });
    }
  }
  for (let i=0;i<positive.length;++i) for (let j=i+1;j<positive.length;++j) {
    if (positive[j]-positive[i]>=spanLimit) break;
    for (let k=j+1;k<positive.length && positive[k]-positive[i]<=spanLimit;++k)
      insertShape(positive[i],positive[j],positive[k]);
  }
}
function enumerate(row) {
  if (row.length>=2) verify(row);
  if (row.length===5) return;
  for (let x=row[row.length-1]+1; x<=21; ++x) {
    const extended=[...row,x];
    if (isB3(extended)) enumerate(extended);
  }
}
enumerate([0]);
verify([0,1,4,13,40,121,364,1093]);
verify([0,6,14,23,47,68,120,252,324,540,941,1556,2027,2723,3128,3746,4860,5586,6582,7826]);
check(counts.square>0 && counts.primitive>0,'nonvacuous coverage');
console.log(JSON.stringify(counts));
