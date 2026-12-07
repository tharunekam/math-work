import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {execFileSync} from "node:child_process";
import {readFileSync,readdirSync,writeFileSync} from "node:fs";
import {fileURLToPath} from "node:url";
import {gunzipSync} from "node:zlib";
import {closeInventoryMasks,encodeDeltas} from "../../close_raw_rectangle_rules.mjs";
import {indexSeedClosure} from "./index_high_prefix_seeds.mjs";

const here=new URL(".",import.meta.url);
const raw=(path)=>readFileSync(new URL(path,here),"utf8");
const json=(path)=>JSON.parse(raw(path));
const hash=(bytes)=>createHash("sha256").update(bytes).digest("hex");
const zip=fileURLToPath(new URL("../../../n51-diagonal-results/47542798706/joined-catalogue.zip",here));
assert.equal(hash(readFileSync(zip)),"3fadb5c8b60e39ebf5cd564655c89a7390e1e447dd071c72002be2462b334418");
const delta=gunzipSync(execFileSync("unzip",["-p",zip,"combined.delta.gz"],{maxBuffer:32*1024*1024}));
assert.equal(hash(delta),"56f118abc1cc8f24ca15841701de12d1ef31e2f8cbccacd85d79fe5063a4f6cc");
function* historical() {
  let previous=0n,d=0n,shift=0n,count=0;
  for(const byte of delta){d|=BigInt(byte&127)<<shift;if(byte&128){shift+=7n;continue;}
    assert(d>0n);previous+=d;yield previous;d=shift=0n;count++;}
  assert.equal(shift,0n);assert.equal(count,1047721);
}
const archive=json("../physical-macros/verified-archive-recipes.json");
assert.equal(archive.rules.length,4077);
const added=new Set(raw("siss21-22-geometric-roots.txt").trim().split(/\s+/));
for(const order of [23,24,25]){
  const dir=new URL("../siss"+order+"/",here);
  for(const filename of readdirSync(dir).filter(s=>s.startsWith("through52-coordinates-"))){
    for(const board of JSON.parse(readFileSync(new URL(filename,dir),"utf8")))added.add(board.mask);
  }
}
for(const b of json("shaped-trade-coordinates-0.json"))added.add(b.mask);
for(const r of json("../n98-residual-rectangles/new-donors-all-original-prefixes96.json").cases)added.add(r[1]);
added.add(json("../physical-macros/target51/raw-204-positive.json").raw.mask);
assert([...added].every(h=>BigInt("0x"+h)<(1n<<102n)));
const rows=json("../../complete-geometric-rule-high-complements.json").rows;
const entries=rows.filter(r=>r[0]==="N127-2");
assert.equal(entries.length,1);
const [id,n,high,hex]=entries[0],target=BigInt("0x"+hex);
assert.equal(n,127);assert.equal((BigInt("0x"+high)^target)+1n,1n<<127n);
const idx=indexSeedClosure(historical(),archive.roots.concat([...added]),archive.rules);
const compatible=idx.filter(target);
const useful=archive.rules.filter(([,h])=>(BigInt("0x"+h)&~compatible.eligible)===0n);
const closure=closeInventoryMasks(compatible.survivors,useful);
const admissible=[];
for(const m of closure.known)if(!(m&~target))admissible.push(m);
const output=encodeDeltas(admissible);
writeFileSync("n127-two.delta",output);
writeFileSync("n127-two.tsv",id+" "+hex+"\n");
console.log(JSON.stringify({id,n,high,hex,newRoots:added.size,allSeeds:idx.counts,
  eligibleSeeds:compatible.survivors.length,retainedRules:useful.length,
  closureStates:closure.known.size,eligibleBoards:admissible.length,
  outputBytes:output.length,sha256:hash(output),rounds:closure.rounds}));
