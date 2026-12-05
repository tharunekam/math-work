#!/usr/bin/env node
'use strict';
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');
const hash=b=>crypto.createHash('sha256').update(b).digest('hex');
const [formulaFile,rosterFile,historicalFile,outDir]=process.argv.slice(2);
const formula=fs.readFileSync(formulaFile),rosterBytes=fs.readFileSync(rosterFile),historicalRaw=fs.readFileSync(historicalFile);
if(hash(formula)!=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'||hash(rosterBytes)!=='31ddc2388f82da684bd318eb6a72f0dea6234ed5b0713b3db427735db9c6a612')throw Error('incorrect original');
const base=formula.toString().trimEnd().split('\n').slice(1).map(x=>x.trim().split(/\s+/).slice(0,-1).map(Number)),roster=JSON.parse(rosterBytes);
const historical=JSON.parse(historicalRaw), covered=new Set(historical.native.covered_ids);
if(covered.size!==1775||roster.length!==2191)throw Error('prior authenticated guard coverage');
const makeBCP=function makeBCP(rs){const neighbor=Array.from({length:557},()=>[]),size=Int16Array.from(rs,r=>r.length),singles=[];rs.forEach((r,i)=>{if(r.length===1)singles.push(i);for(const l of r)neighbor[278+l].push(i)});return g=>{const st=new Int8Array(279),counts=size.slice(),queue=[],trail=[],hints=[];let contradiction=false;function put(l,id){const v=Math.abs(l),s=Math.sign(l);if(st[v]===s)return;if(st[v]===-s){contradiction=true;if(id)hints.push(id);return}st[v]=s;queue.push(l);if(id){hints.push(id);trail.push(l)}}for(const l of g)put(l,0);for(const i of singles)if(!contradiction)put(rs[i][0],i+1);for(let k=0;k<queue.length&&!contradiction;k++){for(const i of neighbor[278-queue[k]]){if(--counts[i]>1)continue;let open=0,sat=false;for(const v of rs[i]){const b=st[Math.abs(v)]*Math.sign(v);if(b===1){sat=true;break}if(!b)open=v}if(sat)continue;if(!open){hints.push(i+1);contradiction=true;break}put(open,i+1);if(contradiction)break}}return{st,contradiction,trail,hints}}};
const P=makeBCP(base);
function ordered(org,k){
  if(k===0)return org;
  if(k===1)return org.slice().reverse();
  if(k===2)return org.slice().sort((a,b)=>Number(b>0)-Number(a>0));
  function rank(x){let v=(Math.imul(Math.abs(x)+130,16777619)^Math.imul(k+777,0x85ebca6b))>>>0;v^=v>>>16;v=Math.imul(v,0x7feb352d);return (v^v>>>15)>>>0}
  return org.slice().sort((a,b)=>rank(a)-rank(b));
}
function RUP(guard,rows,hints){
  const a=new Int8Array(279);
  for(const x of guard){if(a[Math.abs(x)]===-Math.sign(x))throw Error('direct split contradiction');a[Math.abs(x)]=Math.sign(x)}
  const forced=[];
  for(const [j,n]of hints.entries()){
    const row=rows[n-1];if(!row||row.some(x=>a[Math.abs(x)]===Math.sign(x)))throw Error('satisfied or missing proof hint '+n);
    const open=row.filter(x=>!a[Math.abs(x)]);
    if(!open.length){if(j!==hints.length-1)throw Error('surplus original hints');return {bad:true,forced,a}}
    if(open.length!==1)throw Error('nonunit proof hint '+n);
    const x=open[0];a[Math.abs(x)]=Math.sign(x);forced.push(x);
  }
  return {bad:false,forced,a};
}
const derivations=new Map(), counts={known_regional:0,computed_orders:8,strict_signed_clauses:0,source_only_rup:0};
for(const id of covered){
  if(id<1200||id>1800)continue;
  counts.known_regional++;
  const org=roster[id];
  for(let k=0;k<counts.computed_orders;k++){
    let small=org.slice();
    for(const v of ordered(org,k)){
      const next=small.filter(x=>x!==v),q=P(next);
      if(q.contradiction||q.st[Math.abs(v)]===Math.sign(v))small=next;
    }
    if(small.length===org.length)continue;
    const key=small.slice().sort((a,b)=>a-b).join(',');
    if(derivations.has(key))continue;
    const hit=P(small),q=RUP(small,base,hit.hints);
    if(q.bad!==hit.contradiction||(!q.bad&&!org.every(l=>q.a[Math.abs(l)]===Math.sign(l))))throw Error('unproved smaller guard '+id);
    const entry={id,original_guard:org,strict_guard:small,removed:org.filter(x=>!small.includes(x)),row:small.map(x=>-x),source_hints:hit.hints,original_rup_contradiction:q.bad};
    derivations.set(key,entry);
  }
}
const rows=[...derivations.values()];counts.strict_signed_clauses=rows.length;counts.source_only_rup=rows.filter(x=>x.original_rup_contradiction).length;
const learned=rows.map(x=>x.row);
const augmented=base.concat(learned),P2=makeBCP(augmented),added=[];
for(let id=0;id<roster.length;id++){
  if(covered.has(id))continue;
  const g=roster[id],s=P(g),t=P2(g);
  if(s.contradiction)throw Error('previous coverage omitted a bare-unit contradiction '+id);
  const gain=t.trail.filter(x=>s.st[Math.abs(x)]!==Math.sign(x));
  if(!gain.length&&!t.contradiction)continue;
  const independent=RUP(g,augmented,t.hints);
  if(independent.bad!==t.contradiction||!gain.every(x=>independent.a[Math.abs(x)]===Math.sign(x)))throw Error('combined scalar discrepancy');
  added.push({id,guard:g,new_units:gain,conflict:t.contradiction,hints:t.hints,used_rows:[...new Set(t.hints.filter(x=>x>base.length).map(x=>x-base.length-1))]});
}
const summary={original_sha256:hash(formula),roster_sha256:hash(rosterBytes),prior_proof_ledger_sha256:hash(historicalRaw),prior_current_source_count:covered.size,counts,open_guard_cases_checked:roster.length-covered.size,novel_conflicts:added.filter(x=>x.conflict).map(x=>x.id),novel_unit_cases:added.filter(x=>x.new_units.length).map(x=>x.id),numerical_only:true,whole_H4_proved:false};
fs.mkdirSync(outDir,{recursive:true});fs.writeFileSync(path.join(outDir,'catalogue.json'),JSON.stringify(rows)+'\n');fs.writeFileSync(path.join(outDir,'unit-and-closure-traces.json'),JSON.stringify(added,null,2)+'\n');
summary.catalogue_sha256=hash(fs.readFileSync(path.join(outDir,'catalogue.json')));fs.writeFileSync(path.join(outDir,'summary.json'),JSON.stringify(summary,null,2)+'\n');
console.log(JSON.stringify(summary));