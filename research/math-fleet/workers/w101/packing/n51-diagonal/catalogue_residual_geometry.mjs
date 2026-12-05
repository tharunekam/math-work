// Reproduce with
// SQUARE_MASK_OUTPUT=squares.txt node combined_oblong_catalogue.mjs
// node catalogue_residual_geometry.mjs squares.txt 39 48 20 12000000
import {readFileSync} from "node:fs";
import {eventBox} from "./fixed_oblong_event_box.mjs";

const [path,lower,upper,countBound,eventBound] = process.argv.slice(2);
const lo=Number(lower), hi=Number(upper), cap=Number(countBound), budget=Number(eventBound);
if (!path || ![lo,hi,cap,budget].every(Number.isSafeInteger) || lo<1 || hi<lo ||
    cap<=0 || cap>30 || budget<=0) throw new Error("expected MASKS_PATH LOW HIGH COUNT_LIMIT EVENT_LIMIT");

const catalogue = readFileSync(path,"utf8").trim().split(/\r?\n/).map(hex => {
  const mask=BigInt("0x"+hex);
  let area=0, count=0, maximum=0;
  for (let x=mask; x; x>>=1n) {
    ++maximum;
    if (x&1n) {
      area+=maximum*(maximum+1);
      ++count;
    }
  }
  const side=Math.sqrt(area);
  if (!Number.isInteger(side)) throw new Error("invalid square area for "+hex);
  return {mask,hex,side,maximum,count};
}).filter(board=>board.maximum<=hi);
const cases=[];
for (let n=lo; n<=hi; ++n) {
  const total=n*(n+1)*(n+2)/3;
  if (total%4) continue;
  const prefix=(1n<<BigInt(n))-1n, groups=new Map(), regions=new Map();
  for (const b of catalogue) {
    if (b.maximum>n) continue;
    if (!groups.has(b.side)) groups.set(b.side,[]);
    groups.get(b.side).push(b);
  }
  function remember(mask,side,known) {
    if (!mask || mask.toString(2).length+1>side) return;
    const hex=mask.toString(16);
    if (!regions.has(hex)) regions.set(hex,{side,hex,known:known.map(b=>b.hex)});
  }
  for (const [s,first] of groups) {
    const other=Math.sqrt(total-s*s);
    if (Number.isInteger(other) && other>0 && !(other%2)) {
      for (const b of first) if (n-b.count<=cap) remember(prefix^b.mask,other,[b]);
    }
    for (const [t,second] of groups) {
      if (t<s) continue;
      const side=Math.sqrt(total-s*s-t*t);
      if (!Number.isInteger(side) || side<=0 || side%2) continue;
      for (const [i,b] of first.entries()) {
        for (let j=t===s?i+1:0; j<second.length; ++j) {
          const d=second[j];
          if (n-b.count-d.count>cap || (b.mask & d.mask)) continue;
          remember(prefix^b.mask^d.mask,side,[b,d]);
        }
      }
    }
  }
  for (const region of regions.values()) {
    const check=eventBox(region.side,region.side,region.hex,budget);
    cases.push({n,...region,status:check.status,visits:check.visits,completeSchedules:check.complete,
      geometricNodes:check.geoNodes,solution:check.solution});
  }
}
console.log(JSON.stringify({lo,hi,cap,budget,cases},null,2));
