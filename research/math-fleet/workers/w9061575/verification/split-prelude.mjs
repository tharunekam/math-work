import {readFileSync,writeFileSync,mkdirSync} from "node:fs";
import {join} from "node:path";

const [input,dest]=process.argv.slice(2);
if(!input||!dest||process.argv.length!==4)
  throw Error("usage: node split-prelude.mjs TargetGrouped.lean OUTPUT_DIRECTORY");
const assembled=readFileSync(input,"utf8");
mkdirSync(dest,{recursive:true});
for(const name of ["CoarseData","ShortPi","WheelData","RankCutoffs","CommonPrimeTest"]) {
  const old=readFileSync(new URL("../legendre/"+name+".lean",import.meta.url),"utf8");
  const imports=old.split("\n").filter(line=>/^import [A-Za-z0-9_.]+$/.test(line));
  const open="section From"+name+"\n",close="\nend From"+name;
  const begin=assembled.indexOf(open),end=assembled.indexOf(close,begin+open.length);
  if(begin<0||end<0)throw Error("missing numerical section "+name);
  const body=assembled.slice(begin+open.length,end);
  if((body.match(/  have [a-zA-Z\d_]+ : allOK /g)||[]).length<12)
    throw Error("expected grouped numerical declarations in "+name);
  writeFileSync(join(dest,name+".lean"),imports.join("\n")+"\n\n"+body+"\n");
}
