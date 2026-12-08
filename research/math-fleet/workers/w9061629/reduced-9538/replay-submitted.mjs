import fs from "node:fs";
import {createHash} from "node:crypto";
import {fileURLToPath} from "node:url";
import {encode16,admissible} from "./formula.mjs";
import {explainChoices} from "./decision-trace/explain-choices.mjs";
import {replayResolution} from "./resolution.mjs";

const root=fileURLToPath(new URL("./",import.meta.url));
const folder=root+"reduced-candidate/proofs/", [name]=fs.readdirSync(folder);
const source=fs.readFileSync(folder+name,"utf8");
const hash=data=>createHash("sha256").update(data).digest("hex");
function numbers(s,field,big=false) {
  const m=s.match(new RegExp("private def "+field+" : Array Nat := #\\[([^\\]]*)\\]"));
  if(!m)throw Error("Missing array "+field);
  return m[1].trim().split(/,\s*/).map(x=>big?BigInt(x):Number(x));
}
const block=source.split("namespace OMA.E107ReachChoices")[1].split("end OMA.E107ReachChoices")[0];
const first=numbers(block,"first"), after=numbers(block,"after"), offset=numbers(block,"offset"),
      symbols=numbers(block,"symbols"), lengths=numbers(block,"lengths"), words=numbers(block,"words",true);
const fuel=Number(block.match(/let pair := symbol (\d+) 1 0 x/)[1]);
const active=BigInt(source.match(/private def selectedMask : Nat := (0x[0-9a-f]+)/)[1]);
const formula=encode16(), all=admissible(), raw=formula.clauses.filter((_,i)=>(active>>BigInt(i))&1n);
if(words.length!==990 || lengths.length!==990 || raw.length!==9538)throw Error("Wrong source dimensions");
const valid=numbers(source,"validWords");
if(JSON.stringify(valid)!==JSON.stringify(all))throw Error("Sign word classification mismatch");
const bits=Array.from({length:14},(_,i)=>formula.ids.get("o"+[i,i+1,i+2].join(",")));
const decisionsHash=createHash("sha256"), eventsHash=createHash("sha256");
let count=0,conflicts=0,parents=0,weakened=0,maxConflicts=0;
const started=Date.now();
for(let j=0;j<990;j++){
  let stream=words[j],remaining=lengths[j],read=0;
  const branches=[];
  while(remaining-->0){
    let code=0,found=false;
    for(let len=1;len<=fuel;len++){
      code=2*code+Number(stream&1n);stream>>=1n;
      if(first[len]<=code && code<after[len]){
        const lit=symbols[offset[len]+code-first[len]];
        if(!lit)throw Error("Invalid code");
        branches.push(lit%2?-(lit>>1):lit>>1);
        found=true;break;
      }
    }
    if(!found)throw Error("No Huffman match");
  }
  if(stream!==1n)throw Error("Extra bits");
  const data=Buffer.alloc(2*branches.length);
  branches.forEach((v,k)=>data.writeInt16LE(v,2*k));decisionsHash.update(data);
  const units=bits.map((v,i)=>(all[j]>>i&1)?v:-v);
  const r=explainChoices(formula.vars,raw,units,()=>branches[read++],60000);
  if(!r.unsat || read!==branches.length || r.conflicts>4096)throw Error("Wrong terminal or Lean loop bound at "+j);
  replayResolution(raw,units,r.events);
  count+=read;conflicts+=r.conflicts;maxConflicts=Math.max(maxConflicts,r.conflicts);
  for(const [ps,extra] of r.events){parents+=ps.length;weakened+=extra.length}
  eventsHash.update(JSON.stringify(r.events)+"\n");
}
const summary={source_sha256:hash(source),clauses:raw.length,variables:formula.vars,
  sign_cases:990,decisions:count,conflicts,parents,weakenings:weakened,max_conflicts_per_case:maxConflicts,
  decisions_sha256:decisionsHash.digest("hex"),resolution_sha256:eventsHash.digest("hex"),seconds:(Date.now()-started)/1000};
fs.writeFileSync(root+"reduced-candidate/literal-replay.json",JSON.stringify(summary,null,2)+"\n");
console.log(summary);
