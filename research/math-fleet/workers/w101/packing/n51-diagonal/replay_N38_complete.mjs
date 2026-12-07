// Run from this directory in a checkout of the W101 worker branch.
import fs from "node:fs";
import { gunzipSync } from "node:zlib";
const read = p => fs.readFileSync(p, "utf8");
const json = p => JSON.parse(read(p));
const decode = b => gunzipSync(Buffer.from(b, "base64"));
function assert(ok, msg) { if (!ok) throw Error(msg); }
function prefixFrontier(n,small,low) {
 const pop=m=>m.toString(2).replace(/0/g,'').length,full=(1n<<BigInt(n))-1n, total=n*(n+1)*(n+2)/3, records=new Map,positives=[];let groups=0;
 function visit(m,sides,path,original){
 if(pop(m)<7*sides.length)return;if(!sides.length){if(!m)positives.push([original,path]);return;}
 let unique=[...new Set(sides)], choices=unique.filter(s=>s<=40).map(s=>(small[s]??[]).filter(a=>(a&m)===a).map(a=>[s,a]));
 let k=Math.floor(pop(m)/sides.length);if(k<=9)choices.push(unique.flatMap(s=>(low[s]??[]).filter(a=>pop(a)<=k&&(a&m)===a).map(a=>[s,a])));
 if(!choices.length){let key=m.toString(16)+':'+sides.join(',');if(!records.has(key))records.set(key,[m.toString(16),sides,path,original]);return;}
 choices.sort((a,b)=>a.length-b.length);for(const [s,a] of choices[0]){if(sides.length===1&&a!==m)continue;let next=[...sides];next.splice(next.indexOf(s),1);visit(m^a,next,[...path,[s,a.toString(16)]],original);}
 }
 function sides(rem,g,lo,arr){if(g===0){if(!rem){groups++;visit(full,arr,[],arr);}return;} for(let s=lo;s*s*g<=rem;s+=2)sides(rem-s*s,g-1,s,[...arr,s]);}
 for(let g=2;7*g<=n;g++)sides(total,g,16,[]);return {groups,records:[...records.values()],positives}; }
const small = {}, low = {};
let prev=0n, diff=0n, shift=0n;
for (const b of decode(json("../r121/finite-square-inventory-masks.json").gzip_base64)) {
  diff |= BigInt(b&127)<<shift;
  if (b&128) { shift+=7n; continue; }
  prev+=diff; diff=0n; shift=0n;
  let area=0, pos=1, work=prev;
  for (;work;work>>=1n,pos++) if (work&1n) area+=pos*(pos+1);
  const side=Math.sqrt(area);
  if (side<=40 && Number.isInteger(side)) (small[side]??=new Set).add(prev);
}
for (const file of ["atlas_residual_small38.json","atlas_residual_small40_44.json"]) {
  for (const row of json("../r121/"+file).data) {
    if (row.side>40) continue;
    const ins=small[row.side]??=new Set;
    for (const [mask,side,tiles] of row.novel) {
      const bits=tiles.reduce((m,t)=>m|(1n<<BigInt(t[0]-1)),0n);
      assert(BigInt(mask)===bits && side===row.side,"inventory encoding"); ins.add(bits);
    }
    assert(row.result.split(" ")[0]==="EXHAUSTED" && ins.size===+row.result.split(" ")[2],"small-side count");
  }
}
for (const t of [json("all-up-to-eight-tiles-labels38.json").stdout,read("nine-oblongs-through36.txt"),read("nine-oblongs-largest37-38.txt")]) {
  for (const l of t.split("\n")) if (l.startsWith("witness ")) {
    const [,h,s]=l.split(" "); (low[s]??=new Set).add(BigInt("0x"+h));
  }
}
const arrays = o=>Object.fromEntries(Object.entries(o).map(([k,v])=>[k,[...v]]));
const front=prefixFrontier(38,arrays(small),arrays(low));
assert(front.groups===470 && !front.positives.length && front.records.length===96,"full prefix frontier");
const expected=new Set, indices=new Map, stand=new Map;
function readMasks(gz,summary) {
  const lines=decode(gz).toString("utf8").trim().split("\n");
  assert(lines.includes(summary) && !lines.some(l=>l.startsWith("partial ")),"unfinished single");
  return lines.filter(l=>l.startsWith("witness ")).map(l=>BigInt("0x"+l.split(" ")[2]));
}
for (const [m,s,k,t,summary,gz] of json("N38-fixed-cardinality-subfrontier.json").records)
  indices.set(BigInt(m).toString(16)+":"+s,readMasks(gz,summary));
for (const [n,s,t,summary,gz] of json("N38-standalone-side-anchor-checkpoint.json").rows)
  stand.set(s,readMasks(gz,summary));
const receipt=json("N38-complete-geometric-receipt.json");
assert(receipt.side84.counters[4]===1 && receipt.side84.counters[5]===0,"84 anchor classification");
stand.set(84,[BigInt("0x"+receipt.side84.soleMask)]);
function key(m,sides){ return m.toString(16)+":"+sides.join(","); }
for (const [m,sides,removed] of front.records) {
  const bits=BigInt("0x"+m);
  if (sides.length===2) { expected.add(key(bits,sides)); continue; }
  assert(sides.length===3,"remaining boards");
  for (const s of new Set(sides)) {
    const sub=removed.length?indices.get(m+":"+s):stand.get(s);
    assert(sub!==undefined,"missing single inventory");
    const next=sides.slice();next.splice(sides.indexOf(s),1);
    for (const r of sub) expected.add(key(bits^r,next));
  }
}
const seen=new Set; let nodes=0;
for(const [mask,a,b,counters,count] of receipt.pairRows) {
  const k=key(BigInt('0x'+mask),[a,b]);assert(expected.has(k)&&!seen.has(k),"duplicate or extraneous search"); seen.add(k);
  assert(counters[6]===0&&counters[7]===0,"found witness or incomplete search"); nodes+=count;
}
assert(seen.size===expected.size && seen.size===254 && nodes===9400634595,"final coverage");
console.log(JSON.stringify({areaTuples:front.groups,initialResiduals:front.records.length,distinctPairQueries:seen.size,searchStates:nodes,prefix:38,fullTilings:0}));
