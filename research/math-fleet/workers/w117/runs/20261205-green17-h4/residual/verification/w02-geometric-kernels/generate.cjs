#!/usr/bin/env node
"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto"),cp=require("node:child_process");
function convert(cnfText,ledgerText,raw,auditText,start=0,count=10) {
 const assert=(x,m)=>{if(!x)throw Error(m)}, N=278, bits=Array.from({length:N},(_,i)=>1n<<BigInt(i)), bitIndex=new Map(bits.map((b,i)=>[b,i]));
 const audit=JSON.parse(auditText), ledger=JSON.parse(ledgerText), all=audit.records.filter(x=>!x.in_767).sort((a,b)=>a.bytes-b.bytes||a.ledger_index-b.ledger_index), cohort=all.slice(start,start+count);
 assert(ledger.length===488&&audit.count===118&&raw.length===audit.proof_bytes&&cohort.length===count,"input counts");
 const lines=cnfText.trimEnd().split(/\r?\n/);assert(lines[0].trim()==="p cnf 278 21602","formula header");
 const orig=lines.slice(1).map(line=>{let c=line.trim().split(/\s+/).map(Number);assert(c.pop()===0&&c.every(x=>Number.isInteger(x)&&x!==0&&Math.abs(x)<=N),"formula clause");return c});
 assert(orig.length===21602,"formula count");
 const origins=[],originClauses=[];
 function origin(c,tag){origins.push(tag);originClauses.push(c)}
 for(let j=0;j<Math.floor(277/2);j++)for(let a=0;a<278-2*(j+1);a++)origin(Array.from({length:3},(_,t)=>-(a+t*(j+1)+1)),`.red ${j} ${a}`);
 for(let j=0;j<Math.floor(277/16);j++)for(let a=0;a<278-16*(j+1);a++)origin(Array.from({length:17},(_,t)=>a+t*(j+1)+1),`.blue ${j} ${a}`);
 for(let j=0;j<139;j++)origin([-(278-2*(j+1)+1),-(278-(j+1)+1)],`.pair ${j}`);
 origin([-278],".end277");origin([-277],".end276");origin(Array.from({length:15},(_,i)=>262+i),".witness");
 assert(orig.length===origins.length&&orig.every((c,i)=>c.join(",")===originClauses[i].join(",")),"exact Lean Origin geometry/ordering mismatch");
 const pair=Array(N).fill(0n),third=Array.from({length:N},()=>Array(N).fill(0n)),neg=Array.from({length:N},()=>[]),pos=[];let blue=0n;
 for(let i=0;i<orig.length;i++){const c=orig[i],id=i+1;if(c.every(x=>x>0)){pos.push({id,vars:c,mask:c.reduce((m,v)=>m|bits[v-1],0n)});continue}assert(c.every(x=>x<0),"mixed clause");const t=c.map(x=>-x-1);
  for(const v of t)neg[v].push({id,need:t.filter(x=>x!==v).reduce((m,x)=>m|bits[x],0n)});
  if(t.length===1)blue|=bits[t[0]];else if(t.length===2){pair[t[0]]|=bits[t[1]];pair[t[1]]|=bits[t[0]]}else{assert(t.length===3,"negative arity");for(let k=0;k<3;k++){const a=t[(k+1)%3],b=t[(k+2)%3];third[a][b]|=bits[t[k]];third[b][a]|=bits[t[k]];}}
 }
 function place(v,r,b){const q0=bits[v];assert(!((r|b)&q0),"place assigned");b|=pair[v];let q=r;while(q){const t=q&-q;q-=t;b|=third[v][bitIndex.get(t)]}assert(!(b&r),"place conflict");return [r|q0,b]}
 // Independent strict checker: each hint is a nonsatisfied unit or the final conflict.
 function replayStrict(db,clause,hints){const assigned=new Set(clause.map(x=>-x));assert(assigned.size===clause.length&&[...assigned].every(x=>!assigned.has(-x)),"bad conclusion");for(let j=0;j<hints.length;j++){const id=hints[j];assert(Number.isInteger(id)&&id>0&&id<=db.length,"hint range");const c=db[id-1];assert(c.every(x=>!assigned.has(x)),"satisfied hint");const free=c.filter(x=>!assigned.has(-x));if(free.length===0){assert(j+1===hints.length,"early conflict");return true}assert(free.length===1,"nonunit hint");assigned.add(free[0]);}throw Error("no final conflict")}
 // Trace actual assignment dependencies and remove hints not used by the final conflict.
 function sliceHints(db,clause,hints){const val=new Int8Array(N+1),why=new Int32Array(N+1);why.fill(-1);const units=[];for(const l of clause){const v=Math.abs(l);assert(val[v]===0,"initial duplicate");val[v]=l>0?-1:1}
  let conflict=-1;for(let k=0;k<hints.length;k++){const c=db[hints[k]-1];assert(c,"hint range");let free=0,n=0;for(const l of c){const v=Math.abs(l),s=l>0?1:-1;assert(val[v]!==s,"satisfied slice hint");if(val[v]===0){free=l;n++}}if(n===0){assert(k===hints.length-1,"early slice conflict");conflict=k;break}assert(n===1,"nonunit slice hint");const v=Math.abs(free);val[v]=free>0?1:-1;why[v]=k;units[k]=free}
  assert(conflict>=0,"missing slice conflict");const keep=new Set([conflict]);function need(l){const k=why[Math.abs(l)];if(k<0||keep.has(k))return;keep.add(k);for(const q of db[hints[k]-1])if(q!==units[k])need(q)}
  for(const l of db[hints[conflict]-1])need(l);const out=hints.filter((_,k)=>keep.has(k));replayStrict(db,clause,out);return out
 }
 const records=[], cases=[];
 for(const row of cohort){assert(row.guard_order_equal&&!row.in_767,"cohort overlap or guard order");const guard=ledger[row.ledger_index].cube;assert(new Set(guard.map(Math.abs)).size===guard.length,"root guard duplicates");const base=orig.length+guard.length,db=[...orig,...guard.map(x=>[x])],rootUnits=guard.map((_,i)=>orig.length+i+1);let p=row.offset,fullHints=0,stats={};const trace=[];const add=k=>stats[k]=(stats[k]||0)+1;
  function emit(clause,hints){replayStrict(db,clause,hints);fullHints+=hints.length;const sliced=sliceHints(db,clause,hints);trace.push([clause,sliced]);db.push(clause);return db.length}
  function visit(r,b,choices){assert(p+2<=row.offset+row.bytes,"proof overread");const x=raw[p]+256*raw[p+1];p+=2;assert(x>0&&x<=pos.length,"edge ID");const e=pos[x-1];assert(!(e.mask&r),"already satisfied edge");let avail=e.mask&~b;add(!avail?"conflicts":!(avail&(avail-1n))?"forced":"branches");
   const children=[],previous=[];let working=b;while(avail){const bit=avail&-avail;avail-=bit;const v=bitIndex.get(bit),[rr,bb]=place(v,r,working);children.push(visit(rr,bb,[...choices,...previous,v+1]));working|=bit;previous.push(-(v+1))}
   const known=new Set([...guard,...choices]),hints=[...rootUnits];
   for(const v of e.vars){if(!(b&bits[v-1])||known.has(-v))continue;assert(!known.has(v),"red in false edge");const reason=neg[v-1].find(z=>(z.need&r)===z.need);assert(reason,"no original reason for inferred blue");hints.push(reason.id)}
   hints.push(...children,e.id);return emit(choices.map(x=>-x),hints);
  }
  let r=0n,b=blue,conflict=false;for(const v of guard)if(v<0)b|=bits[-v-1];for(const v of guard){if(v<0)continue;if(b&bits[v-1]){assert(row.bytes===0,"unexpected immediate conflict");add("immediate_guard_conflict");const red=guard.filter(x=>x>0).reduce((m,x)=>m|bits[x-1],0n),reason=neg[v-1].find(z=>(z.need&red)===z.need);assert(reason,"no root conflict reason");emit([], [...rootUnits,reason.id]);conflict=true;break}[r,b]=place(v-1,r,b)}if(!conflict)visit(r,b,[]);
  assert(p===row.offset+row.bytes&&trace.length>0&&trace.at(-1)[0].length===0&&Object.keys(stats).length===Object.keys(row.stats).length&&Object.entries(stats).every(([k,v])=>row.stats[k]===v),"geometric replay mismatch");
  // Recheck the entire original restricted proof independently from a fresh database.
  const originalDB=[...orig,...guard.map(x=>[x])];for(const [c,h] of trace){replayStrict(originalDB,c,h);originalDB.push(c)}
  const used=[...new Set(trace.flatMap(([,h])=>h.filter(id=>id<=base)))].sort((a,b)=>a-b),localMap=new Map(used.map((id,i)=>[id,i+1]));
  const sparseOrigin=used.map(id=>id<=orig.length?origins[id-1]:`.guard (${Math.abs(guard[id-orig.length-1])-1}, ${guard[id-orig.length-1]>0?"true":"false"})`);
  const sparseDB=used.map(id=>id<=orig.length?orig[id-1]:[guard[id-orig.length-1]]);
  const sparseTrace=trace.map(([c,h])=>[c,h.map(id=>id<=base?localMap.get(id):used.length+id-base)]);
  for(const [c,h] of sparseTrace){replayStrict(sparseDB,c,h);sparseDB.push(c)}
  const info={ledger_index:row.ledger_index,terminal_id:row.terminal_id,guard,source_offset:row.offset,source_bytes:row.bytes,steps:trace.length,full_hints:fullHints,sliced_hints:trace.reduce((a,[,h])=>a+h.length,0),original_origins:used.filter(id=>id<=orig.length).length,guard_origins:used.filter(id=>id>orig.length).length,original_replayed:true,sparse_replayed:true};
  records.push(info);cases.push({info,origins:sparseOrigin,trace:sparseTrace});
 }
 const lit=x=>`(${Math.abs(x)-1}, ${x>0?"true":"false"})`, ls=x=>`[${x.map(lit).join(", ")}]`, ns=x=>`[${x.join(", ")}]`;
 const modules={};for(let i=0;i<cases.length;i+=5){const group=cases.slice(i,i+5),name=`W02Geometric${String(Math.floor((start+i)/5)).padStart(2,"0")}`;
  const entries=group.map(x=>`  ⟨${ls([...x.info.guard].reverse())}, [${x.origins.join(", ")}], [\n${x.trace.map(([c,h])=>`    (${ls(c)}, ${ns(h)})`).join(",\n")}\n  ]⟩`).join(",\n");
  modules[name+".lean"]=`import HistoricalMultiCore\n\nnamespace Green17Bridge.Historical.${name}\nopen Green17Bridge.Sparse\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n/-- Original W02 geometric certificates translated without a solver into sparse ordered RUP. -/\ndef entries : List Multipath := [\n${entries}\n]\n\ntheorem provenance : entries.all Multipath.hasOrigins = true := by decide +kernel\ntheorem replays : entries.all Multipath.replays = true := by decide +kernel\ndef guards := entries.map Multipath.guard\ntheorem excludes : ∀ cube ∈ guards, ExcludesCube counterexampleCNF cube :=\n  exclude_multipath_group entries provenance replays\nend Green17Bridge.Historical.${name}\n#print axioms Green17Bridge.Historical.${name}.excludes\n`;
 }
 return {records,modules,totals:{steps:records.reduce((a,r)=>a+r.steps,0),full_hints:records.reduce((a,r)=>a+r.full_hints,0),sliced_hints:records.reduce((a,r)=>a+r.sliced_hints,0),count:records.length},cohort:{start,count}};
}
const root=cp.execFileSync("git",["rev-parse","--show-toplevel"],{encoding:"utf8"}).trim();
const base="research/math-fleet/workers/w117/runs/20261205-green17-h4/residual/",oldbase="research/math-fleet/workers/w02/runs/20261203T2245Z-green17-h4/progress-0030/lookahead/hitting/outer-audit/replay-batch/batch-0018/",pin="a04d5cb89b668ae60654f82a8ae8ee722f1e0b6a",oldpin="45189b33ef86e3cff307f2d750d328e6d536655b";
function read(ref,p){return cp.execFileSync("git",["-C",root,"show",ref+":"+p],{maxBuffer:32*1024*1024})}
const cnf=read(pin,base+"inputs/formula.cnf"),ledger=read(pin,base+"inputs/ledger.json"),tape=read(oldpin,oldbase+"original-geometric.bin"),audit=read(pin,base+"verification/composition/w02-118-geometric-historical-replay.json");
const hashes=JSON.parse(audit).source_hashes;for(const [b,h] of [[cnf,hashes.cnf],[ledger,hashes.ledger],[tape,hashes.binary]])if(crypto.createHash("sha256").update(b).digest("hex")!==h)throw Error("source hash mismatch");
const out=process.argv[2];if(!out)throw Error("usage: node generate.cjs OUTPUT_DIR [start=0] [count=10]");
const result=convert(cnf.toString("utf8"),ledger.toString("utf8"),tape,audit.toString("utf8"),Number(process.argv[3]||0),Number(process.argv[4]||10));
fs.mkdirSync(out,{recursive:true});for(const [name,content] of Object.entries(result.modules))fs.writeFileSync(path.join(out,name),content);
console.log(JSON.stringify({records:result.records,totals:result.totals,cohort:result.cohort},null,2));
