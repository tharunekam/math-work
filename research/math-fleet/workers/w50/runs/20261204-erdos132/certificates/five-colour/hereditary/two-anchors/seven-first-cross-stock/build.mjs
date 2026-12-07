import fs from "node:fs";
import {fileURLToPath} from "node:url";
import path from "node:path";
import {createHash} from "node:crypto";
import {verify} from "./synthetic_and_dual.mjs";
import {replaySeven} from "./integer_reference.mjs";
import {makeSources} from "./lean_pages.mjs";
const here=path.dirname(fileURLToPath(import.meta.url)),out=path.resolve(process.argv[2]);fs.mkdirSync(out,{recursive:true});
const read=p=>fs.readFileSync(path.resolve(here,p),"utf8"),sha=t=>createHash("sha256").update(t).digest("hex");
const man=JSON.parse(read("manifest.json")),words=read("../fourth-site-resultants/fourth-sites.json");if(sha(words)!==man.site_table_sha256)throw Error("wrong input site map");
const a=JSON.parse(words).arities.find(x=>x.m===7),rows=[];if(a.hex.length!==200)throw Error("incomplete seventh-root rows");
for(let j=0;j<10;j++)for(let k=0;k<10;k++){const i=2*(10*j+k),v=parseInt(a.hex.slice(i,i+2),16);rows.push([7,j,k,a.primes[v>>7],(v&15)-4,(v>>4)&7]);}
const {reports}=verify(7,rows,1051);if(replaySeven(reports)!==890||sha(JSON.stringify(reports))!==man.full_signed_7_source_sha256)throw Error("primary signed table differs");
const files=makeSources(reports);for(const {module,sha256} of man.source){const t=read(module+".lean");if(sha(t)!==sha256)throw Error("source changed: "+module);fs.writeFileSync(path.join(out,module+".lean"),t);}
for(const {module,sha256} of man.generated){const t=files.get(module);if(!t||sha(t)!==sha256)throw Error("generated source differs: "+module);fs.writeFileSync(path.join(out,module+".lean"),t);}
console.log("Reconstructed 100 signed heptagon rows, 890 exact Bezout identities and "+files.size+" hash-locked Lean source modules.");
