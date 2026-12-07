// Exact cycle census for all edge-normalized words of the requested widths.
// Integer bit zero is the fixed leading black site. Higher bits are arbitrary.
import { readFileSync } from "node:fs";

function entries(counts) {
  return [...counts].sort((a,b) => a[0]-b[0]);
}

function add(counts,key,value) {
  counts.set(key,(counts.get(key) ?? 0)+value);
}

function direct(width) {
  const count=2**(width-1), mask=2**width-1;
  const visited=new Uint8Array(Math.ceil(count/8));
  const histogram=new Map();
  let cycles=0, period=0, witness=0;
  for(let initial=0; initial<count; initial++) {
    if(visited[initial>>>3] & (1<<(initial&7))) continue;
    let current=initial, length=0;
    do {
      const bit=1<<(current&7);
      if(visited[current>>>3]&bit) throw Error("Noncyclic component");
      visited[current>>>3]|=bit;
      const row=2*current+1;
      current=((row^((row<<1)|(row<<2)))&mask)>>>1;
      length++;
    } while(current!==initial);
    if(length&(length-1)) throw Error("Cycle length is not dyadic");
    add(histogram,length,1);
    cycles++;
    if(length>period) { period=length; witness=2*initial+1; }
  }
  const orders=entries(histogram);
  if(orders.reduce((s,[n,m])=>s+n*m,0)!==count) throw Error("Coverage");
  return {width,states:count,cycles,period,witness,orders};
}

function lifted(width) {
  // A cycle one bit narrower has two lifts. The new bit flips around the
  // cycle exactly when the two nearest existing bits have odd OR-parity.
  const base=width-1, count=2**(base-1), mask=2**base-1;
  const visited=new Uint8Array(Math.ceil(count/8));
  const histogram=new Map(), odd=new Map();
  let coverage=0;
  for(let initial=0; initial<count; initial++) {
    if(visited[initial>>>3] & (1<<(initial&7))) continue;
    let row=2*initial+1, length=0, parity=0;
    do {
      const index=row>>>1;
      visited[index>>>3]|=1<<(index&7);
      const a=(row>>>(base-1))&1, b=base>=2?(row>>>(base-2))&1:0;
      parity^=a^b^(a&b);
      const near=row<<1, far=row<<2;
      row=(row^near^far^(near&far))&mask;
      length++;
    } while(row!==2*initial+1);
    if(parity) { add(histogram,2*length,1); add(odd,length,1); }
    else add(histogram,length,2);
    coverage+=length;
  }
  if(coverage!==count) throw Error("Lift coverage");
  return {orders:entries(histogram),odd_fibers:entries(odd),basestates:count};
}

const reference=JSON.parse(readFileSync(new URL("./census.json",import.meta.url),"utf8"));
const limit=Number(process.argv[2] ?? 30);
if(!Number.isInteger(limit) || limit<2 || limit>30) throw Error("Width must lie in [2,30]");
for(let width=2; width<=limit; width++){
  const first=direct(width), second=lifted(width), record=reference.widths[width-2];
  if(JSON.stringify(first)!==JSON.stringify(record.direct) ||
      JSON.stringify(second.orders)!==JSON.stringify(first.orders) ||
      JSON.stringify(second.odd_fibers)!==JSON.stringify(record.lift.odd_fibers) ||
      second.basestates!==record.lift.basestates) throw Error("Original census disagrees at "+width);
}
console.log("All direct orbit counts and all independently lifted multiplicities agree through width "+limit);
