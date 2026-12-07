// Read one hexadecimal square-inventory mask per line, as exported by
// combined_oblong_catalogue.mjs. Optional coordinates are recovered by the
// fixed-inventory geometric search only for the first requested candidates.
import {readFileSync} from "node:fs";
import {fixedValleys} from "./fixed_inventory_valleys.mjs";

const [path,capText="126",countText="0"]=process.argv.slice(2);
const cap=Number(capText),count=Number(countText);
const existing=new Set(readFileSync(path,"utf8").trim().split(/\r?\n/));
const groups=new Map();
for (const hex of existing) {
  const mask=BigInt("0x"+hex);
  let area=0, k=0;
  for (let rest=mask; rest; rest>>=1n) {
    ++k;
    if (rest&1n) area+=k*(k+1);
  }
  const side=Math.sqrt(area);
  if (!Number.isInteger(side)) throw new Error("input area mismatch");
  if (side>cap) continue;
  if (!groups.has(side)) groups.set(side,[]);
  groups.get(side).push({hex,mask});
}
const output=new Map();
for (const [h,boards] of [...groups].sort(([a],[b])=>a-b)) {
  if (h<2) continue;
  const strip=3n<<BigInt(h-2);
  for (const [i,a] of boards.entries()) {
    if (a.mask&strip) continue;
    for (let j=0; j<i; ++j) {
      const b=boards[j];
      if (b.mask&(strip|a.mask)) continue;
      const hex=(a.mask|b.mask|strip).toString(16);
      if (!existing.has(hex) && !output.has(hex)) output.set(hex,[h,a.hex,b.hex]);
    }
  }
}
function recover(h,hex) {
  const labels=[];
  let k=0;
  for (let m=BigInt("0x"+hex); m; m>>=1n) {
    ++k;
    if (m&1n) labels.push(k);
  }
  return fixedValleys(h,labels,250000);
}
const geometries=[];
for (const [hex,[h,a,b]] of [...output].slice(0,count)) {
  const first=recover(h,a), second=recover(h,b);
  if (!first.solution || !second.solution) continue;
  const tiles=[...first.solution,...second.solution.map(([k,x,y,w,t])=>[k,x+h,y,w,t]),
    [h-1,0,h,h-1,h],[h,h-1,h,h+1,h]];
  const side=2*h, cells=new Uint8Array(side*side);
  let mask=0n;
  for (const [k,x,y,w,t] of tiles) {
    const bit=1n<<BigInt(k-1);
    if (mask&bit || Math.min(w,t)!==k || Math.max(w,t)!==k+1 || x<0 || y<0 ||
        x+w>side || y+t>side) throw new Error("invalid shelf tile");
    mask|=bit;
    for (let xx=x;xx<x+w;++xx) for (let yy=y;yy<y+t;++yy)
      if (cells[xx+yy*side]++) throw new Error("overlap");
  }
  if (mask.toString(16)!==hex || !cells.every(x=>x===1)) throw new Error("coverage");
  geometries.push({hex,side,parents:[a,b],tiles});
}
console.log(JSON.stringify({bound:cap,inputs:existing.size,newInventories:output.size,
  recipes:Object.fromEntries(output),geometries}));
