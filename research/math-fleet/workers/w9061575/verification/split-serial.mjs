import {mkdirSync,readFileSync,writeFileSync} from "node:fs";
import {join} from "node:path";

function splitSerial(source) {
  const marker=source.indexOf("/-- The 86 positive indices");
  if(marker<0)throw Error("missing canonical conclusion");
  const tail=source.slice(marker), body=source.slice(0,marker).split(/(?=^private abbrev p\d+ := Packet )/m);
  const small=body.shift(), common=small.slice(0,small.indexOf("private theorem at_small"));
  if(!common.includes("import FoldNormal") || !common.includes("namespace A257926Finite.Legendre\n"))
    throw Error("expected the ordinary serial certificate");
  const ns="A257926Finite.Legendre.SerialRoots";
  const nameSpace=prefix=>prefix.replace("namespace A257926Finite.Legendre\n","namespace "+ns+"\n");
  const header=nameSpace(common),end="\nend "+ns+"\n",files=new Map();
  const expose=s=>s.replace(/^private theorem (ranked_\d+) /gm,"theorem $1 ");
  files.set("SerialSmall.lean",nameSpace(expose(small.trimEnd()))+"\n"+end);
  const manifest=[];
  for(const part of body) {
    const m=/^private abbrev p(\d+) := Packet (\d+)/.exec(part);
    const base="SerialRoot"+m[1].padStart(2,"0"),text=header+expose(part.trimEnd())+"\n"+end;
    const roots=[...text.matchAll(/^theorem ranked_(\d+) /gm)].map(r=>Number(r[1]));
    if(roots.length!==1||roots[0]!==Number(m[2]))throw Error("rank is missing or misbound");
    const packets=[...part.matchAll(/^private theorem h\d+_\d+ /gm)].length;
    files.set(base+".lean",text);
    manifest.push({module:base,prime:roots[0],opaque_prefixes:packets});
  }
  const imports=["SerialSmall",...manifest.map(r=>r.module)].map(n=>"import "+n).join("\n");
  files.set("SerialComplete.lean",imports+"\n\nnamespace A257926Finite.Legendre\nopen OMA.S_oeis_a257926 SerialRoots\n\n"+tail);
  if(manifest.length!==47||manifest.reduce((n,r)=>n+r.opaque_prefixes,0)!==1548)throw Error("missing root or packet");
  return {files,manifest};
}

const [directory]=process.argv.slice(2);
if(!directory||process.argv.length!==3)throw Error("usage: node split-serial.mjs OUTPUT_DIRECTORY");
const source=readFileSync(new URL("../legendre/SolutionSerialNormal.lean",import.meta.url),"utf8");
const {files,manifest}=splitSerial(source);
mkdirSync(directory,{recursive:true});
for(const [name,text] of files)writeFileSync(join(directory,name),text);
writeFileSync(join(directory,"manifest.json"),JSON.stringify(manifest,null,2)+"\n");
