#!/usr/bin/env node
"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto"),cp=require("node:child_process");
function convertUnits(cnfText,ledgerText,treeText,lratText,auditText,broaderText){
 const assert=(x,m)=>{if(!x)throw Error(m)}, ledger=JSON.parse(ledgerText), audit=JSON.parse(auditText), broader=new Set([...JSON.parse(broaderText).conditional_basis_ids,1846]);
 assert(ledger.length===488&&broader.size===767&&audit.count===118,"baseline counts");
 const lines=cnfText.trimEnd().split(/\r?\n/);assert(lines[0].trim()==="p cnf 278 21602","cnf header");
 const orig=lines.slice(1).map(line=>{const c=line.trim().split(/\s+/).map(Number);assert(c.pop()===0&&c.every(x=>Number.isInteger(x)&&x!==0&&Math.abs(x)<=278),"clause");return c});
 const origins=[],expected=[];function add(c,tag){expected.push(c);origins.push(tag)}
 for(let j=0;j<Math.floor(277/2);j++)for(let a=0;a<278-2*(j+1);a++)add(Array.from({length:3},(_,t)=>-(a+t*(j+1)+1)),`.red ${j} ${a}`);
 for(let j=0;j<Math.floor(277/16);j++)for(let a=0;a<278-16*(j+1);a++)add(Array.from({length:17},(_,t)=>a+t*(j+1)+1),`.blue ${j} ${a}`);
 for(let j=0;j<139;j++)add([-(278-2*(j+1)+1),-(278-(j+1)+1)],`.pair ${j}`);
 add([-278],".end277");add([-277],".end276");add(Array.from({length:15},(_,i)=>262+i),".witness");
 assert(orig.length===21602&&orig.length===expected.length&&orig.every((c,i)=>c.join(",")===expected[i].join(",")),"exact Lean clause geometry");
 const trees={};for(const m of treeText.matchAll(/(?:private )?def (part[0-9]+|historicalTree) : CaseTree :=\s*\n\s*([^\n]+)/g)){const tokens=m[2].match(/\(|\)|\.split|\.leaf|part\d+|\d+/g);assert(tokens.join("")===m[2].replace(/\s/g,""),"tree syntax");let i=0;function parse(){const x=tokens[i++];if(x===".leaf")return null;if(x in trees)return trees[x];assert(x==="("&&tokens[i++]===".split","tree split");const v=Number(tokens[i++])+1,l=parse(),r=parse();assert(tokens[i++]===")","tree closing");return [v,l,r]}trees[m[1]]=parse();assert(i===tokens.length,"tree trailing");}
 const guards=[];function walk(t,g){if(t===null){guards.push(g);return}walk(t[1],[...g,t[0]]);walk(t[2],[...g,-t[0]])}walk(trees.historicalTree,[]);
 const key=g=>[...g].sort((a,b)=>a-b).join(","),byGuard=new Map(guards.map((g,i)=>[key(g),i])),byLedger=new Map(ledger.map((r,i)=>[key(r.cube),i]));
 assert(guards.length===2191&&byGuard.size===2191&&byLedger.size===488,"guard counts");
 function strict(db,initial,hints){const as=new Set(initial);assert(as.size===initial.length&&initial.every(l=>!as.has(-l)),"initial");for(let j=0;j<hints.length;j++){const c=db[hints[j]-1];assert(c&&c.every(x=>!as.has(x)),"invalid or satisfied hint");const free=c.filter(x=>!as.has(-x));if(!free.length){assert(j===hints.length-1,"early conflict");return true}assert(free.length===1,"nonunit");as.add(free[0]);}throw Error("no conflict")}
 const rec=[],units=[];const rows=lratText.trim().split(/\r?\n/);assert(rows.length===18,"18 LRAT rows");const geometric=new Set(audit.records.map(r=>r.ledger_index)),seen=new Set();
 for(let i=0;i<rows.length;i++){const row=rows[i].trim().split(/\s+/).map(Number),id=row.shift(),z=row.indexOf(0);assert(id===21603+i&&z>0&&row.at(-1)===0,"LRAT syntax");const clause=row.slice(0,z),hints=row.slice(z+1,-1),g=clause.map(x=>-x);assert(hints.every(x=>Number.isInteger(x)&&x>=1&&x<=21602),"not original-only");
  const index=byLedger.get(key(g)),terminal=byGuard.get(key(g));assert(Number.isInteger(index)&&Number.isInteger(terminal)&&!seen.has(index)&&!geometric.has(index),"exact ledger/disjointness");seen.add(index);strict(orig,g,hints);
  const assignment=new Set(g),why=new Map(),unitByHint=new Map();for(let k=0;k<hints.length;k++){const c=orig[hints[k]-1],free=c.filter(x=>!assignment.has(-x));assert(c.every(x=>!assignment.has(x)),"satisfied");if(free.length===0){assert(k===hints.length-1,"early conflict");break}assert(free.length===1,"nonunit");assignment.add(free[0]);why.set(free[0],k);unitByHint.set(k,free[0]);}
  const selected=new Set([hints.length-1]),usedPremises=new Set();
  function needFalse(l){const trueLit=-l;if(!why.has(trueLit)){assert(g.includes(trueLit),"not initial");usedPremises.add(trueLit);return}const k=why.get(trueLit);if(selected.has(k))return;selected.add(k);for(const x of orig[hints[k]-1])if(x!==unitByHint.get(k))needFalse(x)}
  for(const l of orig[hints.at(-1)-1])needFalse(l);
  const premises=g.filter(l=>usedPremises.has(l)),sliced=hints.filter((_,k)=>selected.has(k));strict(orig,premises,sliced);const sparse=[...premises.map(x=>[x]),...sliced.map(id=>orig[id-1])];strict(sparse,[],sparse.map((_,i)=>i+1));
  const data={ledger_index:index,terminal_id:terminal,guard:guards[terminal],premises,hints:sliced,original_hints:hints.length,original_guard:g.length,reduced_guard:premises.length,original_only:true,sparse_replayed:true,in_767:broader.has(terminal),guard_order_equal:guards[terminal].join(",")===ledger[index].cube.join(",")};
  rec.push(data);if(!data.in_767)units.push({data,origin:sliced.map(id=>origins[id-1])});
 }
 const lit=x=>`(${Math.abs(x)-1}, ${x>0?"true":"false"})`,ls=x=>`[${x.map(lit).join(", ")}]`;const modules={};for(let i=0;i<units.length;i+=9){const name=`W02Units${String(Math.floor(i/9)).padStart(2,"0")}`,entries=units.slice(i,i+9).map(x=>`  ⟨${ls([...x.data.guard].reverse())}, ${ls(x.data.premises)}, [${x.origin.join(", ")}]⟩`).join(",\n");modules[name+".lean"]=`import HistoricalUnitCore\n\nnamespace Green17Bridge.Historical.${name}\nopen Green17Bridge.Sparse\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n/-- Exact W02 original-CNF unit certificates, independently dependency-sliced. -/\ndef entries : List UnitCertificate := [\n${entries}\n]\n\ntheorem provenance : entries.all UnitCertificate.validOrigins = true := by decide +kernel\ntheorem replays : entries.all UnitCertificate.validReplay = true := by decide +kernel\ndef guards := entries.map UnitCertificate.guard\ntheorem excludes : ∀ cube ∈ guards, ExcludesCube counterexampleCNF cube :=\n  excluded_of_checked_group entries provenance replays\nend Green17Bridge.Historical.${name}\n#print axioms Green17Bridge.Historical.${name}.excludes\n`;}
 return {records:rec,modules,additional_ids:units.map(x=>x.data.terminal_id).sort((a,b)=>a-b),totals:{count:rec.length,additional:units.length,original_hints:rec.reduce((a,r)=>a+r.original_hints,0),sliced_hints:rec.reduce((a,r)=>a+r.hints.length,0),original_guard:rec.reduce((a,r)=>a+r.original_guard,0),reduced_guard:rec.reduce((a,r)=>a+r.reduced_guard,0)}};
}
const root=cp.execFileSync("git",["rev-parse","--show-toplevel"],{encoding:"utf8"}).trim();
const base="research/math-fleet/workers/w117/runs/20261205-green17-h4/residual/",oldbase="research/math-fleet/workers/w02/runs/20261203T2245Z-green17-h4/progress-0030/lookahead/hitting/outer-audit/snapshot-0015/",pin="119950bd7431b7daf2da66f7d7e7848a8e478148",oldpin="45189b33ef86e3cff307f2d750d328e6d536655b";
function read(ref,p){return cp.execFileSync("git",["-C",root,"show",ref+":"+p],{maxBuffer:32*1024*1024})}
const cnf=read(pin,base+"inputs/formula.cnf"),ledger=read(pin,base+"inputs/ledger.json"),tree=read(pin,base+"frontier/historical-cover/HistoricalCover.lean"),lrat=read(oldpin,oldbase+"original-unit-clauses.lrat"),audit=read(pin,base+"verification/composition/w02-118-geometric-historical-replay.json"),broader=read(pin,base+"verification/composition/v9-cross-tape-corrected.json");
const hashes=JSON.parse(audit).source_hashes;for(const [b,h] of [[cnf,hashes.cnf],[ledger,hashes.ledger],[tree,hashes.tree]])if(crypto.createHash("sha256").update(b).digest("hex")!==h)throw Error("source hash mismatch");
const out=process.argv[2];if(!out)throw Error("usage: node generate-units.cjs OUTPUT_DIR");
const result=convertUnits(...[cnf,ledger,tree,lrat,audit,broader].map(b=>b.toString("utf8")));
fs.mkdirSync(out,{recursive:true});for(const [name,content] of Object.entries(result.modules))fs.writeFileSync(path.join(out,name),content);
console.log(JSON.stringify({records:result.records,totals:result.totals,additional_ids:result.additional_ids},null,2));
