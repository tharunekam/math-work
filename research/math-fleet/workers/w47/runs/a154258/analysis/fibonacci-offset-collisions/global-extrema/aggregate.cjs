"use strict";
const fs=require("node:fs"),path=require("node:path");let rows=[],sha=require("node:crypto").createHash("sha256");
function visit(root){for(const item of fs.readdirSync(root,{withFileTypes:true})){const f=path.join(root,item.name);if(item.isDirectory())visit(f);else if(item.name.endsWith(".json")){const packet=JSON.parse(fs.readFileSync(f,"utf8"));rows.push(...packet.results)}}}
visit(process.argv[2]);rows.sort((a,b)=>a.residue-b.residue);if(rows.length!==2039)throw Error("missing residue");
for(let i=0;i<rows.length;i++){const x=rows[i];if(x.residue!==i||x.modulus!==2039||x.exponent_limit!==464||x.shifts!==94786||x.evenNeed!==15||x.oddNeed!==16||x.exit!==0)throw Error("invalid shard");sha.update(JSON.stringify(x)+"\n")}
const pairs=rows.reduce((n,x)=>n+x.pairs,0);if(pairs!==4492145505)throw Error("incomplete pair census");
console.log(JSON.stringify({residues:2039,eligible_shifts:94786,pairs,all_residue_sha256:sha.digest("hex"),nonaxis_above_observed:rows.flatMap(x=>x.exceed),exit:0},null,2));
