import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {createHash} from "node:crypto";

import {replay} from "./replay-core.mjs";

const here=path.dirname(fileURLToPath(import.meta.url));
const base=process.argv[2]||path.resolve(here,"../../vega16/ten");
function load(file,oid){
 const b=fs.readFileSync(path.join(base,file));
 const h=createHash("sha1").update("blob "+b.length+"\0").update(b).digest("hex");
 if(h!==oid)throw Error("Pinned geometry mismatch: "+file);
 return JSON.parse(b);
}
const inputs=[load("polytope.json","147a8b576d5cbc480925b2a558ae83a712ed0213"),
      load("triangulation.json","6d0564e4551d907108e911253a353e72c5e126cd"),
      load("symmetry-cover.json","c2b2e41b0fa9129d574473b3a656ee2cac879ec6")];
const files=fs.readdirSync(here).filter(s=>/^root-[0-9]+\.json$/.test(s)).sort();
for(const file of files)console.log(JSON.stringify(replay(JSON.parse(fs.readFileSync(path.join(here,file))),...inputs)));
