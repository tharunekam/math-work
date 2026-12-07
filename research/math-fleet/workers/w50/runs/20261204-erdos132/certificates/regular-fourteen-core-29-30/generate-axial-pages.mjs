import {readFileSync,writeFileSync,mkdirSync} from "node:fs";
import {resolve,join} from "node:path";
import {emitPages} from "./emit-axial-pages.mjs";
const out=resolve(process.argv[2] ?? "axial-kernel-replay");
mkdirSync(out,{recursive:true});
for(const n of [14,15]) {
  const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),"utf8"));
  const pages=emitPages(read("./axial-model-"+n+".json"),read("./axial-colors-"+n+".json"));
  for(const [module,source] of Object.entries(pages))writeFileSync(join(out,module+".lean"),source);
}
