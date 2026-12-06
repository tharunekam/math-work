import { readFileSync, writeFileSync, mkdirSync, readdirSync } from "node:fs";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { gunzipSync, inflateRawSync } from "node:zlib";
import { fileURLToPath } from "node:url";
import { contactGraph, inverseInteger } from "../resta34/contact_lifts.mjs";
import { singularTargets } from "./singular_targets.mjs";
import { oblongExpansions } from "./oblong_expansions.mjs";
import { projectSquares } from "./project_squares.mjs";
import { verifySweptBox } from "./verify_swept_box.mjs";
import { indexSeedClosure } from "../siss/index_high_prefix_seeds.mjs";
import { anyPrefixPartition } from "../siss/any_high_prefix.mjs";
import { rawAnchorSweep } from "../cross-pair/adjacent-windmill/high-global/raw_anchor_sweep.mjs";
import { project } from "../cross-pair/strip-squares/low52/event_projection.mjs";

const home = new URL(".", import.meta.url);
const json = name => JSON.parse(readFileSync(new URL(name, home), "utf8"));
const bytes = name => readFileSync(new URL(name, home));
const mode = process.argv[2];
if (!["cover", "geometry"].includes(mode)) throw new Error("Expected cover or geometry");
const out = "results";
mkdirSync(out, { recursive:true });
const save = (file, data) => writeFileSync(out + "/" + file, JSON.stringify(data) + "\n");
const hash = data => createHash("sha256").update(data).digest("hex");
const known = new Set();
function decode(data, expected) {
  let last = 0n, shift = 0n, delta = 0n, count = 0;
  for (const v of data) {
    delta |= BigInt(v & 127) << shift;
    if (v & 128) { shift += 7n; continue; }
    if (!delta) throw new Error("Zero historical delta");
    last += delta;
    known.add(last);
    ++count;
    shift = delta = 0n;
  }
  if (count !== expected || shift) throw new Error("Truncated historical data");
}
const archive = "../../../n51-diagonal-results/47542798706/joined-catalogue.zip";
const gz = execFileSync("unzip", ["-p", fileURLToPath(new URL(archive,home)), "combined.delta.gz"], {maxBuffer:32*1024*1024});
const raw = gunzipSync(gz);
if (hash(raw) !== "56f118abc1cc8f24ca15841701de12d1ef31e2f8cbccacd85d79fe5063a4f6cc") throw new Error("Wrong archive bytes");
decode(raw,1047721);
const extra = "../siss22-high/pinned-catalog-62136/";
for (const row of json(extra + "manifest.json").files) decode(Buffer.from(bytes(extra + row.name).toString(),"base64"),row.count);
const add = h => known.add(BigInt("0x" + h));
const high = "../cross-pair/adjacent-windmill/high-global/";
for (const [path,,expected] of json(high+"complete-square-index.json").newMaskShards) {
  const rows = inflateRawSync(Buffer.from(bytes(high+path).toString(),"base64")).toString().trim().split(/\s+/);
  if (rows.length !== expected) throw new Error("Wrong high square count");
  rows.forEach(add);
}
const strip = "../cross-pair/strip-squares/";
for (const f of json(strip+"index.json").files.squares) {
  const txt = bytes(strip + f.path);
  if (hash(txt) !== f.sha256) throw new Error("Corrupt strip inventory");
  const d = JSON.parse(txt);
  for (const row of d.rows ?? d) add(row[0]);
}
json("../cross-pair/adjacent-windmill/one-single-global/all-41290-low-square-masks.json").forEach(add);
for (const path of readdirSync(home)) {
  if (/^census-\d+\.json$/.test(path)) json(path).squares.forEach(row => add(row.record[1]));
  if (/^low52-(new|\d\d)\.json$/.test(path)) json(path).novel.forEach(row => add(row[0]));
}
json("extra-low52-cover.json").fresh.forEach(row => add(row[0]));
const knownCount = known.size;
const cap = 64, maxSide = Math.floor(Math.sqrt(cap*(cap+1)*(cap+2)/3));
const refs = json("../../jandhyala-oblong-donors-248.json").raw_files;
const books = new Map();
const addRule = ([k,h]) => { if (k<=maxSide) books.set(k+"/"+h,[k,h]); };
json("../cpss/catalogue-27/all-10555-parent-masks.json").rows.forEach(addRule);
addRule([199,"f39e365db56b5c"]);
for (const name of readdirSync(home)) {
  if (/^census-\d+\.json$/.test(name)) json(name).newOblongs.forEach(row=>addRule(row.record));
}
for (const i of [12,33,34,71,72]) {
  const g = contactGraph(refs[i][4]), matrix = g.rows.map(row=>row.slice());
  matrix.at(-1).fill(0);
  matrix.at(-1)[g.endx] = 1;
  const result = singularTargets(g,inverseInteger(matrix),maxSide);
  for (const candidate of result.oblongs) {
    const [k,h] = candidate.record;
    if (books.has(k+"/"+h)) continue;
    verifySweptBox(...candidate.geometry,h);
    addRule([k,h]);
  }
  for (const candidate of result.squares) {
    const h = candidate.record[1], mask = BigInt("0x"+h);
    if (known.has(mask)) continue;
    verifySweptBox(...candidate.geometry,h);
    known.add(mask);
  }
}
const ex = oblongExpansions([...books.values()],cap,maxSide);
save("expanded-oblong-counts.json",{cap,maxSide,ruleCount:books.size,measure:ex.measure});
const fresh = new Map();
let chunk=[], inputs=0;
function projectChunk() {
  if (!chunk.length) return;
  const result = projectSquares(chunk,ex.alternatives,maxSide);
  for (const [h,parent] of result.masks) {
    if (!known.has(BigInt("0x"+h)) && !fresh.has(h)) fresh.set(h,parent);
  }
  inputs += chunk.length;
  console.log(JSON.stringify({inputs,eligible:result.eligible,tests:result.tests,distinctNew:fresh.size}));
  chunk=[];
}
for (const mask of known) {
  chunk.push(mask.toString(16));
  if (chunk.length===15000) projectChunk();
}
projectChunk();
const rows = [...fresh.keys()];
save("inventory.json",{knownCount,knownAfterSingular:known.size,cap,maxSide,generated:[...fresh]});
for (const h of rows) known.add(BigInt("0x"+h));
if (mode === "cover") {
  const ix = indexSeedClosure(known,[],[]);
  for (let at=0; at<rows.length; at+=64) {
    const batch = rows.slice(at,at+64);
    const result = rawAnchorSweep(null,null,batch,1,cap,null,anyPrefixPartition,null,ix);
    save("cover-"+at+".json",{at,batch,result});
    if (result.found.length) { console.log(JSON.stringify(result.found)); break; }
  }
} else {
  const cases = [];
  for (const [h,parent] of fresh) {
    const mask = BigInt("0x"+h), labels=mask.toString(2).replaceAll("0","").length;
    let squareArea=0;
    for(let v=mask;v;v&=v-1n){const k=(v&-v).toString(2).length;squareArea+=k*(k+1);}
    for (let n=mask.toString(2).length; n<=126 && n-labels<=26; ++n) {
      const k=Math.sqrt(n*(n+1)*(n+2)/3-squareArea),left=((1n<<BigInt(n))-1n)^mask;
      if (!Number.isInteger(k)||k<=0||k%2||left.toString(2).length>k||!left) continue;
      cases.push({inventory:h,parent,n,k,left:left.toString(16),size:n-labels});
    }
  }
  cases.sort((a,b)=>a.size-b.size);
  save("two-square-targets.json",cases);
  for (const [i,c] of cases.entries()) {
    const labels=[];
    for (let v=BigInt("0x"+c.left);v;v&=v-1n) labels.push((v&-v).toString(2).length);
    const r = project(c.k,labels,0,Infinity,400000);
    save("geometry-"+i+".json",{target:c,result:r});
    if (r.witness) { console.log(JSON.stringify({target:c,witness:r.witness})); break; }
  }
}
