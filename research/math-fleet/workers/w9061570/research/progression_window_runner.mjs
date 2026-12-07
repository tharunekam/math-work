import { readFileSync,writeFileSync,renameSync,existsSync } from "node:fs";
import { dirname,join } from "node:path";
import { fileURLToPath } from "node:url";
import { sieveProgressions,extendPrimeSieve,fermatWindow } from "./progression_window.mjs";
const here=dirname(fileURLToPath(import.meta.url));
const read=name=>readFileSync(join(here,name),"utf8");
const rows=read("all-families-100m.csv").trim().split("\n").slice(1).map(s=>{
  const [F,C,first,period]=s.split(",").map(Number);return {F,C,first,period};
});
const covered=new Set(read("covered-families.jsonl").trim().split("\n").map(s=>JSON.parse(s)[0]));
const families=rows.filter(r=>!covered.has(r.F));
if(families.length!==476)throw Error("unexpected family census");
const expected=JSON.parse(read("progression-window-20001-100000.json"));
const result=sieveProgressions(families,20001,100000,4000000);
for(const band of expected.extensions)extendPrimeSieve(result.rows,band.from,band.to);
if(JSON.stringify(result.rows)!==JSON.stringify(expected.rows))throw Error("complete sieve replay differs");
const [phase,indexText,output]=process.argv.slice(2);
if(phase==="fermat"){
  if(!output||!Number.isInteger(Number(indexText)))throw Error("Use fermat INDEX OUTPUT.json");
  const candidates=result.rows.filter(r=>r.factor===null).sort((a,b)=>a.length-b.length);
  const row=candidates[Number(indexText)];
  if(!row)throw Error("unknown candidate");
  let previous=existsSync(output)?JSON.parse(readFileSync(output,"utf8")):null;
  do {
    previous=fermatWindow(row,previous,10000);
    writeFileSync(output+".partial",JSON.stringify(previous)+"\n");renameSync(output+".partial",output);
    console.log(JSON.stringify({F:row.F,t:row.t,length:row.length,bits:previous.bits_completed,
      total:previous.total_bits,complete:previous.complete,fermat_pass:previous.fermat_pass}));
  }while(!previous.complete);
}else console.log(JSON.stringify({rows:result.rows.length,factors:result.rows.filter(x=>x.factor!==null).length}));
