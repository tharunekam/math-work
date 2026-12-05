// Run with Node from any directory; optional arguments contain higher-order
// signed lifts in the NDJSON format emitted by high_order_square_lifts.mjs.
import {readFileSync,writeFileSync} from "node:fs";
import {knownSquareInventories} from "./known_square_inventories.mjs";
import {coverPrefixes} from "./catalogue_prefix_exact_cover.mjs";

const read=name=>readFileSync(new URL(name,import.meta.url),"utf8");
const json=name=>JSON.parse(read(name));
const recipes=new Map();
let coordinateChecks=0, coordinateArea=0;
function record(parent,mask) {
  if (parent>126) return;
  if (!recipes.has(parent)) recipes.set(parent,new Set());
  recipes.get(parent).add(mask);
}
function validate(parent,hex,tiles) {
  if (parent>126) return;
  let mask=0n, area=0;
  for (const [i,tile] of tiles.entries()) {
    const [k,x,y,w,h]=tile, bit=1n << BigInt(k-1);
    if ((mask & bit) || Math.min(w,h)!==k || Math.max(w,h)!==k+1 ||
        x<0 || y<0 || x+w>parent || y+h>parent+1)
      throw new Error("out-of-bounds or repeated donor tile in parent "+parent);
    for (let j=0; j<i; ++j) {
      const [,xx,yy,ww,hh]=tiles[j];
      if (x<xx+ww && xx<x+w && y<yy+hh && yy<y+h)
        throw new Error("overlapping donor tiles in parent "+parent);
    }
    mask |= bit;
    area += w*h;
  }
  if (mask!==BigInt("0x"+hex) || area!==parent*(parent+1))
    throw new Error("donor inventory or area mismatch");
  ++coordinateChecks;
  coordinateArea+=area;
  record(parent,mask);
}
for (const file of ["through29","30-35","36-39","40-43","44"]) {
  const data=json("../n51-cpsat/oblong-refinements-"+file+".json");
  if (data.catalogue) {
    for (const {k,recipes:entries} of data.catalogue)
      for (const [mask,tiles] of entries) validate(k,BigInt(mask).toString(16),tiles);
  } else {
    for (const {parent,donors} of data.parents ?? data.results)
      for (const {mask,placements} of donors) validate(parent,BigInt(mask).toString(16),placements);
  }
}
for (const line of read("./donor-seeds.jsonl").trim().split(/\r?\n/))
  validate(...JSON.parse(line));
for (const [parent,,,mask,tiles] of json("./jandhyala-oblong-donors-248.json").raw_files)
  validate(parent,mask,tiles);
const independentCoordinateRecipes=[...recipes.values()].reduce((a,r)=>a+r.size,0);
for (const id of Object.keys(json("./squared-square-rectangular-donors-126.json").donors)) {
  const [parent,hex]=id.split(":");
  record(Number(parent),BigInt("0x"+hex));
}
for (const [parent,n] of [[4,3],[15,8],[55,20],[119,34]])
  record(parent,(1n<<BigInt(n))-1n);
const recipeCount=[...recipes.values()].reduce((a,r)=>a+r.size,0);
if (coordinateChecks!==1089 || coordinateArea!==2520280 || recipeCount!==1250 ||
    independentCoordinateRecipes!==771) throw new Error("source catalogue mismatch");

const known=new Set([...knownSquareInventories()].map(hex=>BigInt("0x"+hex)));
for (const {mask} of json("./n48-seven140-catalogue-completions-through126.json").tests)
  known.add(BigInt("0x"+mask));
for (const path of process.argv.slice(2)) {
  for (const row of readFileSync(path,"utf8").trim().split(/\r?\n/))
    known.add(BigInt("0x"+JSON.parse(row)[0]));
}
const seeds=known.size, rounds=[];
const byBit=[...recipes].map(([k,children])=>[1n << BigInt(k-1),children]);
let pending=[...known];
while (pending.length) {
  const next=[];
  let attempted=0, disjoint=0;
  for (const mask of pending) {
    for (const [bit,children] of byBit) {
      if (!(mask & bit)) continue;
      const rest=mask ^ bit;
      for (const child of children) {
        ++attempted;
        if (rest & child) continue;
        ++disjoint;
        const expanded=rest | child;
        if (known.has(expanded)) continue;
        known.add(expanded);
        next.push(expanded);
      }
    }
  }
  rounds.push([pending.length,attempted,disjoint,next.length]);
  pending=next;
}
const control=coverPrefixes(["3","c","30"],3,6).rows.filter(row=>row.result);
if (control.length!==2 || control[0].result.length!==2 || control[1].result.length!==3)
  throw new Error("exact cover control failed");
const squareMasks=[...known].map(mask=>mask.toString(16));
if (process.env.SQUARE_MASK_OUTPUT) writeFileSync(process.env.SQUARE_MASK_OUTPUT,squareMasks.join("\n")+"\n");
const result=coverPrefixes(squareMasks);
console.log(JSON.stringify({coordinateChecks,coordinateArea,independentCoordinateRecipes,recipeCount,
  seeds,rounds,known:known.size,prefixes:result.rows},null,2));
