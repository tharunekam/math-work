#!/usr/bin/env node
"use strict";
const cp=require("node:child_process"),crypto=require("node:crypto");
function replayMin(cnfText,ledgerText,treeText,raw,minText,auditText,broaderText){
 const assert=(x,m)=>{if(!x)throw Error(m)},N=278,bits=Array.from({length:N},(_,i)=>1n<<BigInt(i)),bitIndex=new Map(bits.map((b,i)=>[b,i]));
 const ledger=JSON.parse(ledgerText),mini=JSON.parse(minText),audit=JSON.parse(auditText),baseline=new Set([...JSON.parse(broaderText).conditional_basis_ids,1846]),byLedger=new Map(audit.records.map(r=>[r.ledger_index,r]));
 assert(ledger.length===488&&mini.cases.length===118&&byLedger.size===118&&baseline.size===767&&raw.length===audit.proof_bytes,"counts");
 const lines=cnfText.trimEnd().split(/\r?\n/);assert(lines[0].trim()==="p cnf 278 21602"&&lines.length===21603,"formula");
 const pair=Array(N).fill(0n),third=Array.from({length:N},()=>Array(N).fill(0n)),pos=[];let blue=0n;
 for(const line of lines.slice(1)){const c=line.trim().split(/\s+/).map(Number);assert(c.pop()===0&&c.every(x=>Number.isInteger(x)&&x!==0&&Math.abs(x)<=N),"clause");
  if(c.every(x=>x>0)){pos.push(c.reduce((m,x)=>m|bits[x-1],0n));continue}assert(c.every(x=>x<0),"mixed clause");const t=c.map(x=>-x-1);
  if(t.length===1)blue|=bits[t[0]];else if(t.length===2){pair[t[0]]|=bits[t[1]];pair[t[1]]|=bits[t[0]]}else{assert(t.length===3,"negative arity");for(let i=0;i<3;i++){const x=t[(i+1)%3],y=t[(i+2)%3];third[x][y]|=bits[t[i]];third[y][x]|=bits[t[i]];}}
 }
 const trees={};for(const m of treeText.matchAll(/(?:private )?def (part[0-9]+|historicalTree) : CaseTree :=\s*\n\s*([^\n]+)/g)){const tok=m[2].match(/\(|\)|\.split|\.leaf|part\d+|\d+/g);assert(tok.join("")===m[2].replace(/\s/g,""),"tree syntax");let j=0;function parse(){const x=tok[j++];if(x===".leaf")return null;if(x in trees)return trees[x];assert(x==="("&&tok[j++]===".split","tree split");const v=Number(tok[j++])+1,l=parse(),r=parse();assert(tok[j++]===")","tree closing");return [v,l,r]}trees[m[1]]=parse();assert(j===tok.length,"tree extra");}
 const guards=[];function walk(t,g){if(t===null){guards.push(g);return}walk(t[1],[...g,t[0]]);walk(t[2],[...g,-t[0]])}walk(trees.historicalTree,[]);const sets=guards.map(g=>new Set(g));assert(guards.length===2191&&new Set(guards.map(g=>[...g].sort((a,b)=>a-b).join(","))).size===2191,"historical guards");
 function place(v,r,b){const bit=bits[v];assert(!((r|b)&bit),"place assigned");b|=pair[v];let q=r;while(q){const t=q&-q;q-=t;b|=third[v][bitIndex.get(t)]}assert(!(b&r),"place conflict");return [r|bit,b]}
 const seen=new Set(),records=[],union=new Set(baseline);for(const row of audit.records)union.add(row.terminal_id);assert(union.size===867,"867 union");
 const total={},allCovered=new Set(),frozenCovered=new Set();let sumOriginal=0,sumMin=0;
 for(const item of mini.cases){const row=byLedger.get(item.ledger_index),g=item.guard,original=ledger[item.ledger_index].cube;assert(row&&!seen.has(item.ledger_index)&&item.original_width===original.length&&item.offset===row.offset&&item.bytes===row.bytes&&g.length===new Set(g.map(Math.abs)).size&&g.every(x=>original.includes(x)),"minimized source binding");seen.add(item.ledger_index);let p=item.offset,end=p+item.bytes,stats={};const add=k=>stats[k]=(stats[k]||0)+1;
  function visit(r,b){assert(p+2<=end,"overread");const x=raw[p]+256*raw[p+1];p+=2;assert(x>0&&x<=pos.length,"edge ID");const edge=pos[x-1];assert(!(edge&r),"satisfied edge");let avail=edge&~b;add(!avail?"conflicts":!(avail&(avail-1n))?"forced":"branches");while(avail){const t=avail&-avail;avail-=t;const [rr,bb]=place(bitIndex.get(t),r,b);visit(rr,bb);b|=t;}}
  let r=0n,b=blue,conflict=false;for(const v of g)if(v<0)b|=bits[-v-1];for(const v of g){if(v<0)continue;if(b&bits[v-1]){assert(item.bytes===0,"unexpected root conflict");add("immediate_guard_conflict");conflict=true;break}[r,b]=place(v-1,r,b)}if(!conflict)visit(r,b);assert(p===end,"unused certificate bytes");
  const covered=[];for(let i=0;i<sets.length;i++)if(g.every(l=>sets[i].has(l))){covered.push(i);allCovered.add(i)}
  const frozen=[];for(let i=0;i<ledger.length;i++)if(g.every(l=>ledger[i].cube.includes(l))){frozen.push(i);frozenCovered.add(i)}
  assert(covered.includes(row.terminal_id)&&frozen.includes(item.ledger_index),"lost source coverage");for(const [k,v] of Object.entries(stats))total[k]=(total[k]||0)+v;
  sumOriginal+=original.length;sumMin+=g.length;records.push({ledger_index:item.ledger_index,terminal_id:row.terminal_id,guard:g,original_width:original.length,minimized_width:g.length,source_offset:item.offset,source_bytes:item.bytes,stats,covered_ids:covered,covered_frozen_indices:frozen,additional_outside_867:covered.filter(i=>!union.has(i))});
 }
 assert(seen.size===118,"missing replay");const additional=[...allCovered].filter(i=>!union.has(i)).sort((a,b)=>a-b);const nonfrozen=additional.filter(i=>!ledger.some(row=>row.cube.length===guards[i].length&&row.cube.every(l=>sets[i].has(l))));
 return {records,total,stats:{proofs:118,original_guard_literals:sumOriginal,minimized_guard_literals:sumMin,distinct_historical_covered:allCovered.size,distinct_frozen_covered:frozenCovered.size,additional_relative_to_867:additional.length,nonfrozen_additional:nonfrozen.length,union_count:867+additional.length},additional_ids:additional,nonfrozen_additional_ids:nonfrozen,covered_ids:[...allCovered].sort((a,b)=>a-b),covered_frozen_indices:[...frozenCovered].sort((a,b)=>a-b)};
}
const root=cp.execFileSync("git",["rev-parse","--show-toplevel"],{encoding:"utf8"}).trim();
const base="research/math-fleet/workers/w117/runs/20261205-green17-h4/residual/",oldbase="research/math-fleet/workers/w02/runs/20261203T2245Z-green17-h4/progress-0030/lookahead/hitting/outer-audit/replay-batch/",pin="9d50a6038b7fcb2b353dc91ae2d3202a56237a94",oldpin="45189b33ef86e3cff307f2d750d328e6d536655b";
function read(ref,p){return cp.execFileSync("git",["-C",root,"show",ref+":"+p],{maxBuffer:32*1024*1024})}
const cnf=read(pin,base+"inputs/formula.cnf"),ledger=read(pin,base+"inputs/ledger.json"),tree=read(pin,base+"frontier/historical-cover/HistoricalCover.lean"),tape=read(oldpin,oldbase+"batch-0018/original-geometric.bin"),mini=read(oldpin,oldbase+"guard-minimized.json"),audit=read(pin,base+"verification/composition/w02-118-geometric-historical-replay.json"),broader=read(pin,base+"verification/composition/v9-cross-tape-corrected.json");
const hashes=JSON.parse(audit).source_hashes;for(const [b,h] of [[cnf,hashes.cnf],[ledger,hashes.ledger],[tree,hashes.tree],[tape,hashes.binary]])if(crypto.createHash("sha256").update(b).digest("hex")!==h)throw Error("source hash mismatch");
console.log(JSON.stringify(replayMin(cnf.toString(),ledger.toString(),tree.toString(),tape,mini.toString(),audit.toString(),broader.toString()),null,2));
