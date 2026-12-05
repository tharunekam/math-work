#!/usr/bin/env node
'use strict';
// Replays the archived uint16 preorders independently using BigInt sets.
// Input is the directory containing the results JSON and its named binary parts.
const fs = require('node:fs');
const path = require('node:path');
const crypto = require('node:crypto');
const hash = bytes => crypto.createHash('sha256').update(bytes).digest('hex');
const original = function originalRows(){const r=[];for(let d=1;2*d<278;d++)for(let a=1;a+2*d<=278;a++)r.push([-a,-(a+d),-(a+2*d)]);for(let d=1;16*d<278;d++)for(let a=1;a+16*d<=278;a++)r.push(Array.from({length:17},(_,j)=>a+j*d));for(let d=1;d<=139;d++)r.push([-(279-2*d),-(279-d)]);r.push([-278],[-277],Array.from({length:15},(_,i)=>262+i));return r};
const pure = function rowsPure(n){const r=[];for(let d=1;2*d<n;d++)for(let a=1;a+2*d<=n;a++)r.push([-a,-(a+d),-(a+2*d)]);for(let d=1;16*d<n;d++)for(let a=1;a+16*d<=n;a++)r.push(Array.from({length:17},(_,j)=>a+d*j));return r};
const audit = function audit(rows,g,raw){const P=rows.filter(r=>r[0]>0),bits=Array.from({length:279},(_,i)=>1n<<BigInt(i)),pair=Array(279).fill(0n),tri=Array.from({length:279},()=>Array(279).fill(0n));let blue=0n;for(const c of rows)if(c[0]<0){const a=c.map(x=>-x);if(a.length===1)blue|=bits[a[0]];else if(a.length===2){pair[a[0]]|=bits[a[1]];pair[a[1]]|=bits[a[0]]}else for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j)tri[a[i]][a[j]]|=bits[a[3-i-j]]}const masks=P.map(r=>r.reduce((m,x)=>m|bits[x],0n)),reds=[],suffix=[],open=[];let rm=0n;for(const x of g)if(x<0)blue|=bits[-x];function redNext(b,x){if(b&bits[x])throw Error('red already blue');b|=pair[x];for(const y of reds)b|=tri[x][y];return b}for(const x of g)if(x>0){blue=redNext(blue,x);rm|=bits[x];reds.push(x)}let at=0,conflicts=0,forced=0,branch=0;function walk(b,r){if(2*at===raw.length){open.push(suffix.slice());return}const e=(raw[at*2]|raw[at*2+1]<<8)-1;at++;if(!P[e]||masks[e]&r)throw Error('bad ordinal');let width=0,position=suffix.length;for(const x of P[e]){if(b&bits[x])continue;width++;const child=redNext(b,x);reds.push(x);suffix.push(x);walk(child,r|bits[x]);reds.pop();suffix.pop();suffix.push(-x);b|=bits[x]}suffix.length=position;if(!width)conflicts++;else if(width===1)forced++;else branch++}walk(blue,rm);if(2*at!==raw.length)throw Error('trailing source');return{nodes:at,conflicts,forced,branch,open}};
const assert = (ok, why) => { if (!ok) throw Error(why); };
const directory=process.argv[2];
const receipt=JSON.parse(fs.readFileSync(path.join(directory,'results.json')));
const packed=Buffer.concat(receipt.parts.map(part=>{
  assert(path.basename(part.name)===part.name,'unexpected part path');
  const data=fs.readFileSync(path.join(directory,part.name));
  assert(hash(data)===part.sha256 && data.length===part.bytes,'damaged '+part.name);
  return data;
}));
assert(hash(packed)===receipt.pack_sha256 && packed.length===receipt.total_bytes,'archive bytes');
const originalRows=original(), verified=new Map();
assert(originalRows.length===21602,'wrong original geometry');
const exactOriginal='p cnf 278 21602\n'+originalRows.map(row=>row.join(' ')+' 0').join('\n')+'\n';
assert(hash(exactOriginal)==='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729','original DIMACS identity');
for(const t of receipt.trials){
  const source=t.n ? pure(t.n) : originalRows, guard=t.guard||t.g;
  if(t.model){
    const red=new Set(t.model), ok=x=> x>0 ? red.has(x) : !red.has(-x);
    assert([...red].every(x=>Number.isInteger(x)&&x>=1&&x<=(t.n||278)),'model range');
    assert(guard.every(ok) && source.every(row=>row.some(ok)),'invalid model '+t.tag);
    console.log(t.tag,'SAT',red.size);
    continue;
  }
  if(t.capped && !t.retained_prefix){ console.log(t.tag,'bounded'); continue; }
  const bytes=packed.subarray(t.byte_offset,t.byte_offset+t.bytes);
  assert(hash(bytes)===t.sha256,'damaged tape '+t.tag);
  const counted=audit(source,guard,bytes),results=t.audit||t.replay;
  if(t.retained_prefix){
    assert(JSON.stringify(counted.open)===JSON.stringify(t.pending),'incorrect exact pending suffixes '+t.tag);
    assert(t.completed===(counted.open.length===0),'incorrect completion '+t.tag);
  }else assert(counted.open.length===0,'incomplete tree '+t.tag);
  for(const key of ['nodes','conflicts','forced','branch'])assert(counted[key]===results[key],'wrong '+key);
  if(counted.open.length===0)verified.set(t.tag,guard);
  console.log(t.tag,counted.open.length?'retained incomplete prefix':'UNSAT',counted.nodes,hash(bytes));
}
if(receipt.resolution){
  const r=receipt.resolution,target=r.all_red.slice().sort((a,b)=>a-b);
  assert(r.trigger_red.length===2 && r.children.length===3,'arity');
  const same=(a,b)=>JSON.stringify(a.slice().sort((x,y)=>x-y))===JSON.stringify(b.slice().sort((x,y)=>x-y));
  assert(same(verified.get(r.children[0]),target.concat(r.trigger_red[0])),'first six-red premise');
  assert(same(verified.get(r.children[1]),target.concat(r.trigger_red[1])),'second six-red premise');
  assert(same(verified.get(r.children[2]),target.concat(r.trigger_red.map(x=>-x))),'two-blue residual');
  console.log('UNSAT',target.join(','),'by the two single-red cases and their joint blue residual');
}

if(receipt.placements){
  const forward=new Set(),all=new Set(),offsets=receipt.pattern_offsets;
  for(const p of receipt.placements){
    const guard=verified.get(p.source).slice().sort((a,b)=>a-b),t=receipt.trials.find(t=>t.tag===p.source);
    assert(guard.every((x,j)=>x===guard[0]+offsets[j]) && p.local_cells===t.n,'window pattern');
    assert(guard[0]===p.forward_first && guard[0]+receipt.base_cells-t.n===p.forward_last,'window spread');
    for(let i=p.forward_first;i<=p.forward_last;i++)forward.add(i);
  }
  for(let i=1;i<=receipt.base_cells-offsets[offsets.length-1];i++){
    assert(forward.has(i),'missing translate '+i);
    all.add(offsets.map(x=>x+i).join(','));
    all.add(offsets.map(x=>i+offsets.at(-1)-x).reverse().join(','));
  }
  assert(forward.size===receipt.translation_count && all.size===receipt.translation_and_reflection_count,'incorrect transported count');
  console.log('verified',all.size,'distinct transported exclusions');
}

if(receipt.frontier_forest){
  const trials=new Map(receipt.trials.map(t=>[t.origin_path,t]));
  for(const t of receipt.trials){
    if(!t.origin_path.includes('.'))continue;
    const k=t.origin_path.lastIndexOf('.'),parent=trials.get(t.origin_path.slice(0,k)),i=Number(t.origin_path.slice(k+1));
    if(!parent)continue;
    assert(JSON.stringify(t.guard)===JSON.stringify(parent.guard.concat(parent.pending[i])),'incorrect child scope '+t.origin_path);
  }
}

if(receipt.external_proofs){
  const exec=require('node:child_process').execFileSync;
  for(const ref of receipt.external_proofs){
    assert(path.basename(ref.directory)===ref.directory,'unexpected linked directory');
    const real=path.join(directory,'..',ref.directory),bytes=fs.readFileSync(path.join(real,'results.json'));
    assert(hash(bytes)===ref.receipt_sha256,'altered linked receipt');
    const input=JSON.parse(bytes),log=exec(process.execPath,[__filename,real],{encoding:'utf8'});
    if(ref.kind==='direct'){
      const t=input.trials.find(z=>z.tag===ref.local_name);
      assert(t && t.n===receipt.domain && log.includes(t.tag+' UNSAT '),'unproved direct link');
      verified.set(ref.alias,t.g);
    }else{
      const q=input.conditional_resolutions.find(z=>z.name===ref.local_name);
      assert(q && input.domain===receipt.domain && log.includes('DERIVED '+q.name+' '+q.guarded_red.join(',')),'unproved resolved link');
      verified.set(ref.alias,q.guarded_red);
    }
  }
}
if(receipt.conditional_resolutions){
  const n=receipt.domain;
  assert(receipt.trials.every(t=>t.n===n),'mixed domain in conditional proof');
  for(const recipe of receipt.conditional_resolutions){
    const target=recipe.guarded_red || recipe.guarded_signed, seen=new Set(target.map(Math.abs));
    assert(target.every(x=>Number.isInteger(x) && x!==0 && Math.abs(x)<=n) && seen.size===target.length,'malformed signed target');
    const blues=[];
    for(const premise of recipe.forced_blue){
      const scope=new Set([...target,premise.variable]), certificate=verified.get(premise.witness);
      assert(certificate && certificate.every(x=>scope.has(x)),'unjustified forced blue '+premise.variable);
      blues.push(-premise.variable);
    }
    const rest=verified.get(recipe.residual), scope=new Set([...target,...blues]);
    assert(rest && rest.every(x=>scope.has(x)),'unverified residual '+recipe.name);
    verified.set(recipe.name,target);
    console.log('DERIVED',recipe.name,target.join(','));
  }
}
