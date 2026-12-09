import {readFileSync,writeFileSync} from "node:fs";
import {createHash} from "node:crypto";
import {allOldColors} from "../survivor-subtree-pruning/completion-palette.mjs";
function rowTapes(models,hard,allOldColors){
 const outputs=[], seen=new Set(), counts=[0,0,0,0];
 for(const p of models){
  if(p.reduce((a,b)=>a|b,0)!==4095){outputs.push([-1]);counts[0]++;continue}
  let code;
  allOldColors(p,colors=>{code=colors.reduce((s,c,i)=>s+c*8**i,0);return true});
  if(code!==undefined){let x=code;const occ=Array(5).fill(0);for(const m of p){const c=x%8;if(c>=5||(occ[c]&m))throw Error('bad five');occ[c]|=m;x=Math.floor(x/8)}outputs.push([code]);counts[1]++;continue}
  const number=hard.get(p.join(','));if(number===undefined)throw Error('original hard row not found '+p);
  const rows=p.slice();for(let i=0;i<13;i++)for(let j=0;j<i;j++){const pair=(1<<i)|(1<<j);if(!p.some(a=>(a&pair)===pair))rows.push(pair)}
  const colors=[],spokes=new Set();let digits=BigInt(number);
  for(let k=0;k<rows.length;k++){const color=Number(digits%16n);digits/=16n;if(color>=12)throw Error('color beyond twelve');
   for(let j=0;j<k;j++)if((rows[j]&rows[k])&&colors[j]===color)throw Error('line conflict');if(rows[k]&4096)spokes.add(color);colors.push(color)}
  if(digits!==0n||spokes.size!==12)throw Error('padding or spokes');
  seen.add(p.join(','));outputs.push([-2,number]);counts[2]++;counts[3]+=rows.length;
 }
 return {outputs,counts,seen:[...seen]};}
const [input,hardFile,output,rankText]=process.argv.slice(2);
const rank=Number(rankText);
const certified = {8:[46880,367,"4b8b95f2ddc6cbf312a72d81576229b534913d3858d3a39abc213886d65396f1"],
                   9:[156962,620,"67324e3604b880d804e8fc7846f02714f236d2f81ae541a954edda62785240d9"]}[rank];
if(!certified)throw Error("usage: node high-palette.mjs RANK.json BANK.ndjson OUT.json 8_OR_9");
const models=JSON.parse(readFileSync(input)).models;
const hard=new Map(readFileSync(hardFile,"utf8").trim().split("\n").map(s=>{
  const [p,code]=JSON.parse(s);return[p.join(","),code];
}));
const result=rowTapes(models,hard,allOldColors),tape=JSON.stringify(result.outputs);
const digest=createHash("sha256").update(tape).digest("hex");
if(models.length!==certified[0]||hard.size!==certified[1]||result.seen.length!==hard.size||digest!==certified[2])
  throw Error("unexpected filtered palette census");
writeFileSync(output,tape+"\n");
console.log(JSON.stringify({rank,count:models.length,outcomes:result.counts,sha256:digest}));
