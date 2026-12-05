// Exclude known square masks (one hex mask per line), and read the wider
// rectangle stream from wider_rectangular_lifts.mjs at gap 1 and raw cap 126.
import {readFileSync} from "node:fs";
import {allLifts} from "./signed_squared_square_lifts.mjs";
const [knownFile,rectangleFile]=process.argv.slice(2);
if (!knownFile || !rectangleFile) throw new Error("usage: node large_oblong_square_substitution.mjs SQUARE_MASKS RECTANGLE_NDJSON");
const known=new Set(readFileSync(knownFile,"utf8").trim().split(/\r?\n/));
const byParent=new Map();
for (const line of readFileSync(rectangleFile,"utf8").trim().split(/\r?\n/)) {
  const [parent,hex]=JSON.parse(line);
  if (parent<=126) continue;
  if (!byParent.has(parent)) byParent.set(parent,[]);
  byParent.get(parent).push({hex,mask:BigInt("0x"+hex)});
}
const read=name=>readFileSync(new URL(name,import.meta.url),"utf8");
const perfect=read("./perfect-square-seeds-21-24.jsonl").trim().split(/\r?\n/).map(JSON.parse);
const imperfect=JSON.parse(read("./imperfect-squared-layouts-13-20.json")).seeds.map(({side,squares})=>
  [side,squares.map(([s,x,y])=>[s,x,y,s,s])]);
const smallMask=(1n<<126n)-1n, seenSources=new Set(), output=new Map();
const counts={one:0,two:0,eligibleOne:0,eligibleTwo:0,pairs:0,newOne:0,newTwo:0};
for (const [i,[side,cells]] of [...perfect,...imperfect].entries()) {
  const result=allLifts(side,cells,353);
  for (const [hex,[width,,certificate]] of result.out ?? []) {
    const mask=BigInt("0x"+hex), high=mask>>126n;
    if (!high || seenSources.has(hex)) continue;
    const remainder=high&(high-1n);
    if (remainder && (remainder&(remainder-1n))) continue;
    seenSources.add(hex);
    const parents=[];
    for (let h=high; h; h&=h-1n)
      parents.push(126+(h&-h).toString(2).length);
    const [p,q]=parents, small=mask&smallMask;
    ++counts[q?"two":"one"];
    const first=(byParent.get(p) ?? []).filter(d=>!(d.mask&small));
    if (!first.length) continue;
    function remember(expanded,slots) {
      const key=expanded.toString(16);
      if (known.has(key) || output.has(key)) return;
      output.set(key,[hex,i,width,certificate,slots]);
      ++counts[q?"newTwo":"newOne"];
    }
    if (!q) {
      ++counts.eligibleOne;
      for (const a of first) remember(small|a.mask,[[p,a.hex]]);
      continue;
    }
    const second=(byParent.get(q) ?? []).filter(d=>!(d.mask&small));
    if (!second.length) continue;
    ++counts.eligibleTwo;
    for (const a of first) for (const b of second) {
      if (a.mask & b.mask) continue;
      ++counts.pairs;
      remember(small|a.mask|b.mask,[[p,a.hex],[q,b.hex]]);
    }
  }
}
console.log(JSON.stringify({counts,known:known.size,recipes:Object.fromEntries(output)}));
