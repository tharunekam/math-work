import {readFileSync,readdirSync} from "node:fs";
import {join} from "node:path";
import {fileURLToPath} from "node:url";
import assert from "node:assert/strict";
import {solve} from "./solve.mjs";
import {fieldOps} from "./field-ops.mjs";
import {primitiveTable} from "./primitive-table.mjs";
import {check} from "./recheck.mjs";
import {emit} from "./emit.mjs";
import {emitHorner} from "./emit-horner.mjs";

const here=fileURLToPath(new URL(".",import.meta.url));
const [wordsFile,modelsFile]=process.argv.slice(2);
if(!wordsFile||!modelsFile)throw Error("Usage: node replay.mjs certificates/L10.json data/solutions.json");
const words=JSON.parse(readFileSync(wordsFile)).patterns,models=JSON.parse(readFileSync(modelsFile));
const files=readdirSync(join(here,"systems")).filter(f=>/^\d{3}\.json$/.test(f)).sort();
const counts={words:0,base:0,univariate:0};
for(const file of files){
  const index=Number(file.slice(0,3)),row=words[index],width=file.slice(0,3);
  const base=solve(row,models[index],fieldOps);
  base.word=row.reduceRight((v,d)=>8n*v+BigInt(d),0n).toString();
  assert.deepEqual(base,JSON.parse(readFileSync(join(here,"systems",file))));
  const next=primitiveTable(row,models[index],base,fieldOps);
  assert.deepEqual(next,JSON.parse(readFileSync(join(here,"eliminants",file))));
  const extra=next.equations.map(e=>({...e,combination:e.combination.map(([tag,i,variables,coefficient])=>
    [1,tag===0?i:i+base.equations.length,variables,coefficient])}));
  check(row,{...base,equations:[...base.equations,...extra]},extra.length);
  assert.equal(emit(index,base),readFileSync(join(here,"lean","TenGramRow"+width+".lean"),"utf8"));
  assert.equal(emitHorner(index,base,next),readFileSync(join(here,"lean","TenHornerRow"+width+".lean"),"utf8"));
  counts.words++; counts.base+=base.equations.length; counts.univariate+=extra.length;
}
assert.deepEqual(counts,{words:20,base:382,univariate:201});
console.log(JSON.stringify(counts,null,2));
