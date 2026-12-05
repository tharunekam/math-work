#!/usr/bin/env node
'use strict';
const fs = require('node:fs');
const path = require('node:path');
const crypto = require('node:crypto');
const zlib = require('node:zlib');
const {search,audit} = require(path.resolve(process.argv[2]));
const [operation,formulaPath,rosterPath,planPath,priorRoot,idText,workPath] = process.argv.slice(3);
const id=Number(idText), plan=JSON.parse(fs.readFileSync(planPath));
const sha=b=>crypto.createHash('sha256').update(b).digest('hex');
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function check(test,message){if(!test)throw Error(message)}
const formula=fs.readFileSync(formulaPath), roster=fs.readFileSync(rosterPath);
check(sha(formula)===plan.original_formula_sha256 && sha(roster)===plan.canonical_roster_sha256,'incorrect frozen inputs');
const source=formula.toString('utf8').trimEnd().split('\n').slice(1).map(line=>line.trim().split(/\s+/).slice(0,-1).map(Number));
const roots=JSON.parse(roster), guard=roots[id],target=plan.targets.find(x=>x.id===id);
check(source.length===21602&&roots.length===2191&&target,'unassigned original case');
const working=path.resolve(workPath),pieces=path.join(working,'pieces'),logFile=path.join(working,'nodes.jsonl'),sumFile=path.join(working,'final.json');
fs.mkdirSync(pieces,{recursive:true});

function records(){
  const result=new Map();
  if(fs.existsSync(logFile)){
    for(const line of fs.readFileSync(logFile,'utf8').trim().split('\n')){
      if(!line)continue;const r=JSON.parse(line);
      check(!result.has(r.path),'duplicate node '+r.path);result.set(r.path,r);
    }
  }
  return result;
}
function unpack(r){
  const zip=fs.readFileSync(path.join(pieces,r.path+'.u16.gz'));check(sha(zip)===r.gzip_sha256,'bad gzip '+r.path);
  const b=zlib.gunzipSync(zip);check(sha(b)===r.raw_sha256&&b.length===2*r.nodes,'bad raw tape '+r.path);return b;
}
function save(db,label,g,raw){
  check(!db.has(label),'duplicate save '+label);
  const q=audit(source,g,raw),zip=zlib.gzipSync(raw,{level:4});
  check(q.nodes*2===raw.length&&q.nodes>0,'empty/incomplete raw');
  const r={path:label,guard:g,nodes:q.nodes,conflicts:q.conflicts,forced:q.forced,branch:q.branch,
    raw_sha256:sha(raw),gzip_sha256:sha(zip),pending:q.open};
  fs.writeFileSync(path.join(pieces,r.path+'.u16.gz'),zip);fs.appendFileSync(logFile,JSON.stringify(r)+'\n');db.set(label,r);return r;
}
function forest(db,recheck){
  const pending=[],order=[],seen=new Set();
  function walk(label,scope){
    const r=db.get(label);
    if(!r){pending.push({path:label,guard:scope});return}
    check(!seen.has(label)&&equal(r.guard,scope),'incorrect scope '+label);seen.add(label);order.push(r);
    if(recheck){
      const q=audit(source,r.guard,unpack(r));
      check(q.nodes===r.nodes&&q.conflicts===r.conflicts&&q.branch===r.branch&&q.forced===r.forced&&equal(q.open,r.pending),'damaged tree '+label);
    }
    r.pending.forEach((s,i)=>walk(label+'.'+i,scope.concat(s)));
  }
  walk('r',guard);check(seen.size===db.size,'unreachable archived fragment');return{pending,order};
}
function stats(db){const a=[...db.values()];return {fragments:a.length,complete_fragments:a.filter(x=>!x.pending.length).length,words:a.reduce((n,r)=>n+r.nodes,0)};}
function restoreKnownRoot(db){
  if(id!==1713||db.size)return;
  const md=JSON.parse(fs.readFileSync(path.join(priorRoot,'results.json'))),t=md.trials[0];
  const pack=Buffer.concat(md.parts.map(p=>{const b=fs.readFileSync(path.join(priorRoot,p.name));check(sha(b)===p.sha256,'root source');return b}));
  check(sha(pack)===md.pack_sha256&&t.sha256===plan.prior_1713_root_sha256&&equal(t.guard,guard),'known initial original1713');
  const r=save(db,'r',guard,pack.subarray(t.byte_offset,t.byte_offset+t.bytes));
  check(r.nodes===420000&&r.pending.length===34&&r.raw_sha256===plan.prior_1713_root_sha256,'known 1713 original prefix');
}
function compareObserved(db){
  if(id!==1713)return null;
  const kids=[...db.values()].filter(r=>r.path.split('.').length===2);
  if(kids.length<34)return {observed:kids.length};
  const n=kids.reduce((s,t)=>s+t.nodes,0),c=kids.filter(t=>!t.pending.length).length,o=kids.reduce((s,t)=>s+t.pending.length,0);
  check(kids.length===34&&n===2440041&&c===19&&o===348,'different reconstructed 1713 wave');
  return {observed:34,words:n,complete:c,pending:o};
}
function solve(){
  const db=records();restoreKnownRoot(db);
  const q=forest(db,false).pending,deadline=Date.now()+Number(process.env.W117_SEGMENT_MINUTES||plan.minutes_per_case)*60000;let i=0,words=stats(db).words;
  const segmentLimit=Math.min(plan.word_limit,words+Number(process.env.W117_SEGMENT_WORDS||plan.word_limit));
  while(i<q.length&&Date.now()<deadline&&words<segmentLimit){
    const job=q[i++],depth=job.path.split('.').length-1;
    let limit=depth===0?420000:depth===1?145000:depth===2?85000:depth===3?190000:330000;
    limit=Math.min(limit,segmentLimit-words);check(limit>0,'remaining word cap');
    const z=search(source,job.guard,limit);
    if(z.model)throw Error('possible original finite model '+job.path+': '+JSON.stringify(z.model));
    const raw=Buffer.from(z.words.buffer,z.words.byteOffset,z.words.byteLength),r=save(db,job.path,job.guard,raw);
    check(r.nodes===z.used&&r.conflicts===z.conflicts&&Boolean(r.pending.length)===z.capped,'search and independent checker disagree');
    words+=r.nodes;r.pending.forEach((s,k)=>q.push({path:job.path+'.'+k,guard:job.guard.concat(s)}));
    if(i===1 || i%50===0)console.log('Source',id,r.path,words,'open',q.length-i);
  }
  const f=forest(db,false),summary={id,guard,complete:f.pending.length===0,remaining:f.pending,counts:stats(db),
    past_1713_reconstruction:compareObserved(db),run:process.env.GITHUB_RUN_ID,head:process.env.GITHUB_SHA,
    original_sha256:sha(formula),roster_sha256:sha(roster),whole_H4_proved:false};
  if(summary.complete){
    const raw=Buffer.concat(f.order.map(unpack)),v=audit(source,guard,raw),zip=zlib.gzipSync(raw,{level:6});
    check(v.open.length===0&&v.nodes===summary.counts.words,'joined ordinal proof');
    summary.whole={nodes:v.nodes,conflicts:v.conflicts,branch:v.branch,forced:v.forced,raw_sha256:sha(raw),gzip_sha256:sha(zip)};
    fs.writeFileSync(path.join(working,'canonical-'+id+'.u16.gz'),zip);
  }
  fs.writeFileSync(sumFile,JSON.stringify(summary,null,2)+'\n');
  console.log('Original canonical',id,'complete',summary.complete,'nodes',summary.counts.words,'open',f.pending.length);
}
function confirm(){
  const s=JSON.parse(fs.readFileSync(sumFile));
  check(s.id===id&&equal(s.guard,guard)&&s.original_sha256===sha(formula)&&s.roster_sha256===sha(roster),'source binding');
  if(s.complete){
    const zip=fs.readFileSync(path.join(working,'canonical-'+id+'.u16.gz')),raw=zlib.gunzipSync(zip),q=audit(source,guard,raw);
    check(sha(zip)===s.whole.gzip_sha256&&sha(raw)===s.whole.raw_sha256&&q.open.length===0,'complete original bytes');
    for(const key of ['nodes','conflicts','branch','forced'])check(q[key]===s.whole[key],'completed count '+key);
  }else{
    const db=records(),q=forest(db,true);check(equal(q.pending,s.remaining)&&equal(stats(db),s.counts),'unresolved exact frontiers');
    check(equal(compareObserved(db),s.past_1713_reconstruction),'observed 1713 reconstruction');
  }
  console.log('Independent readback',id,s.complete,s.counts.words);
}
if(operation==='solve')solve();else if(operation==='verify')confirm();else throw Error(operation);
