import fs from "node:fs";
import assert from "node:assert/strict";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {gunzipSync} from "node:zlib";
import crypto from "node:crypto";
const out=JSON.parse(fs.readFileSync(process.argv[2],"utf8")),here=path.dirname(fileURLToPath(import.meta.url)),root=path.join(here,"../enumeration/row-fiber");
const digests=JSON.parse(fs.readFileSync(path.join(here,"parabolic-propagation-results.json"),"utf8")).inputs;
let found=false;
for(const [filename,hash]of Object.entries(digests)){
 const z=JSON.parse(fs.readFileSync(path.join(root,filename),"utf8"));if(!z.levels.includes(out.n))continue;
 const raw=gunzipSync(Buffer.from(z.gzip_base64,"base64"));assert.equal(crypto.createHash("sha256").update(raw).digest("hex"),hash);
 for(const line of raw.toString().trimEnd().split("\n")){
  const r=JSON.parse(line);if(r.n!==out.n)continue;
  assert.deepEqual(out.signed,r.signed);assert.deepEqual(out.translation,r.translation_distances);assert.deepEqual(out.rotated,r.rotated_translation_distances);found=true;
 }
}
assert(found);const peak=out.signed.indexOf(Math.max(...out.signed));for(let i=1;i<out.signed.length;i++)assert(i<=peak?out.signed[i]>=out.signed[i-1]:out.signed[i]<=out.signed[i-1]);
console.log(JSON.stringify({n:out.n,cutoff:out.M,tail:out.tail,firstTail:out.firstTail,order:out.group,charts:out.charts,pairs:out.enumeratedHalfwordPairs,allRanks:out.signed.length-1,peak}));
