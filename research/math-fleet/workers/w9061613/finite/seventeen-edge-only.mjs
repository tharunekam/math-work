import {sectorCatalog} from './sector-tools.mjs';

// The four anchor-sector seams must match even if all central cells are ignored.
const catalogs = new Map();
function catalog(rows, cols, count) {
  const key = [rows, cols, count].join(',');
  if (!catalogs.has(key)) catalogs.set(key,sectorCatalog(rows, cols, count, 0).fronts);
  return catalogs.get(key);
}
function mate(mask, width) {
  const base = 2**width;
  const complement = base*base-1-mask;
  return (complement%base)*base + Math.floor(complement/base);
}
function index(rows, field) {
  const sets = new Map();
  for (const row of rows) {
    if (!sets.has(row[field])) sets.set(row[field], []);
    sets.get(row[field]).push(row);
  }
  return sets;
}
const cases = [];
for (const a of [7,8]) for (const c of [7,8]) {
  const b=15-a, d=15-c;
  if (catalog(a,c,0).length) throw Error('zero-hole sector');
  for (let k=3;k<=6;k++) for (let i=1;i<=3;i++) for (let j=1;j<=3;j++) {
    const l=9-k-i-j;
    if (l<1 || l>3) continue;
    const north = index(catalog(a,d,i),1), west = index(catalog(b,c,j),0);
    const possible = k===3 ? new Set(catalog(a,c,3).map(([h,v])=>h*65536+v)) : null;
    let outer=0, four=0;
    for (const [h,v] of catalog(b,d,l)) {
      for (const nr of north.get(mate(v,d)) || []) for (const wr of west.get(mate(h,b)) || []) {
        outer++;
        if (possible===null || possible.has(mate(nr[0],a)*65536+mate(wr[1],c))) four++;
      }
    }
    if (four) throw Error('compatible physical frontiers');
    cases.push({dims:[a,b,c,d],holes:[k,i,j,l],outer,four});
  }
}
console.log(JSON.stringify({n:17,cases,totalOuter:cases.reduce((n,c)=>n+c.outer,0),
  totalFour:cases.reduce((n,c)=>n+c.four,0),centralCellsUsed:0}));
