import fs from "node:fs";import {createHash} from "node:crypto";import {verify as replay} from "./residue-search.mjs";import {decode} from "./words.mjs";import {page} from "./emit-page.mjs";import path from "node:path";
const read=f=>fs.readFileSync(new URL(f,import.meta.url),"utf8"),sha=v=>createHash("sha256").update(v).digest("hex");
const wordText=read("physical-words.json"),banks=JSON.parse(wordText),rec=JSON.parse(read("receipt.json"));if(sha(wordText)!==rec.physical_words_sha256)throw Error("wrong initial data");
const req=process.argv[2]?Number(process.argv[2]):null,out=process.argv[3];if(out)fs.mkdirSync(out,{recursive:true});
for(const b of banks.filter(x=>req===null||x.m===req)){
 const rows=decode(b),L=b.m+(b.m>>1),r=rec.field_replays.find(a=>a.m===b.m&&a.p===b.p),hashes=[];let n=0;
 for(let j=0;j<rows.length;j+=8){const slice=rows.slice(j,j+8),pack=slice.map(q=>[b.m,q.anchor[1],q.anchor[2],b.p,q.siteID,0]),g=replay(b.m,pack,b.p);if(g.u!==b.u)throw Error("wrong primitive field evaluation");
   const term=g.reports.map((q,k)=>{if(q.siteID!==slice[k].siteID||JSON.stringify(q.phase||[])!==JSON.stringify(slice[k].phase))throw Error("wrong phase or selected position");return q;});
   for(const q of term){hashes.push(sha(JSON.stringify(q)));n+=q.witnesses?.length||0;}
   if(out){const filename="CompactRow"+b.m+"_"+b.p+"_"+j;fs.writeFileSync(path.join(out,filename+".lean"),page(b.m,b.p,b.u,slice));}
 }
 if(hashes.length!==r.site_records||n!==r.actual_hue_identities||sha(hashes.join("\n")+"\n")!==r.numerical_witnesses_sha256)throw Error("full independent residue-replay digest differs at order "+b.m);
 console.log(b.m,b.p,r.site_records,n);
}
