#!/usr/bin/env node
'use strict';
const fs=require('node:fs'), path=require('node:path'), crypto=require('node:crypto'), zlib=require('node:zlib');
const audit=function audit(rows,g,raw){const P=rows.filter(r=>r[0]>0),bits=Array.from({length:279},(_,i)=>1n<<BigInt(i)),pair=Array(279).fill(0n),tri=Array.from({length:279},()=>Array(279).fill(0n));let blue=0n;for(const c of rows)if(c[0]<0){const a=c.map(x=>-x);if(a.length===1)blue|=bits[a[0]];else if(a.length===2){pair[a[0]]|=bits[a[1]];pair[a[1]]|=bits[a[0]]}else for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j)tri[a[i]][a[j]]|=bits[a[3-i-j]]}const masks=P.map(r=>r.reduce((m,x)=>m|bits[x],0n)),reds=[],suffix=[],open=[];let rm=0n;for(const x of g)if(x<0)blue|=bits[-x];function redNext(b,x){if(b&bits[x])throw Error('red already blue');b|=pair[x];for(const y of reds)b|=tri[x][y];return b}for(const x of g)if(x>0){blue=redNext(blue,x);rm|=bits[x];reds.push(x)}let at=0,conflicts=0,forced=0,branch=0;function walk(b,r){if(2*at===raw.length){open.push(suffix.slice());return}const e=(raw[at*2]|raw[at*2+1]<<8)-1;at++;if(!P[e]||masks[e]&r)throw Error('bad ordinal');let width=0,position=suffix.length;for(const x of P[e]){if(b&bits[x])continue;width++;const child=redNext(b,x);reds.push(x);suffix.push(x);walk(child,r|bits[x]);reds.pop();suffix.pop();suffix.push(-x);b|=bits[x]}suffix.length=position;if(!width)conflicts++;else if(width===1)forced++;else branch++}walk(blue,rm);if(2*at!==raw.length)throw Error('trailing source');return{nodes:at,conflicts,forced,branch,open}};
const original=function originalRows(){const r=[];for(let d=1;2*d<278;d++)for(let a=1;a+2*d<=278;a++)r.push([-a,-(a+d),-(a+2*d)]);for(let d=1;16*d<278;d++)for(let a=1;a+16*d<=278;a++)r.push(Array.from({length:17},(_,j)=>a+j*d));for(let d=1;d<=139;d++)r.push([-(279-2*d),-(279-d)]);r.push([-278],[-277],Array.from({length:15},(_,i)=>262+i));return r};
const hash=x=>crypto.createHash('sha256').update(x).digest('hex');
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const assert=(v,m)=>{if(!v)throw Error(m)};
const [base,rosterPath,formulaPath,out,only]=process.argv.slice(2),here=path.join(base,'complete-canonical-1443');
const manifest=JSON.parse(fs.readFileSync(path.join(here,'case-plan.json'))),roster=fs.readFileSync(rosterPath),originalSource=fs.readFileSync(formulaPath);
assert(hash(roster)===manifest.roster_sha256 && hash(originalSource)===manifest.formula_sha256,'original source');
const guard=JSON.parse(roster)[1443], rows=original(), opts=manifest.options;
assert(equal(guard,manifest.guard),'canonical 1443');
assert(hash('p cnf 278 21602\n'+rows.map(r=>r.join(' ')+' 0').join('\n')+'\n')===hash(originalSource),'original geometry');
const early=JSON.parse(fs.readFileSync(path.join(base,'five-branches.json')));assert(equal(early.canonical_guard,guard) && equal(early.options,opts),'early original scope');
const saved=new Map();
function getLeaves(dir){
  if(saved.has(dir))return saved.get(dir);
  const packet=JSON.parse(fs.readFileSync(path.join(base,dir,'results.json')));
  const bytes=Buffer.concat(packet.parts.map(p=>{
    assert(path.basename(p.name)===p.name,'unexpected packed filename');
    const b=fs.readFileSync(path.join(base,dir,p.name));assert(hash(b)===p.sha256 && b.length===p.bytes,'packed source');
    return b;
  }));
  assert(hash(bytes)===packet.pack_sha256 && bytes.length===packet.total_bytes,'whole pack');
  const result=new Map(packet.trials.map(t=>[t.tag,{guard:t.guard,nodes:t.nodes,bytes:bytes.subarray(t.byte_offset,t.byte_offset+t.bytes),sha:t.sha256,complete:!t.model&&!t.capped}]));saved.set(dir,result);return result;
}
function sourceFor(entry){
  if(entry.source!=='early')return getLeaves(entry.source).get(entry.source_key);
  const c=early.branch_outcomes.find(t=>t.option===entry.source_key);
  const bytes=Buffer.concat(c.parts.map(p=>{
    assert(path.basename(p.file)===p.file,'unexpected ordinal filename');
    const b=fs.readFileSync(path.join(base,p.file));assert(b.length===p.bytes && hash(b)===p.sha256,'early original AP data');
    return b;
  }));
  return {bytes,guard:c.guard,nodes:c.replay.nodes,sha:c.raw_sha256,complete:c.complete};
}
const test=(required,scope)=>required.every(x=>scope.includes(x));
const variables=new Int8Array(279);
for(const v of guard.concat(opts.map(x=>-x))){assert(!variables[Math.abs(v)] || variables[Math.abs(v)]===Math.sign(v),'malformed cover assumptions');variables[Math.abs(v)]=Math.sign(v)}
const covered=[];
for(const [i,id]of manifest.cover_rup.entries()){
  const c=rows[id-1],left=c.filter(v=>variables[Math.abs(v)]===0);
  assert(!c.some(v=>variables[Math.abs(v)]===Math.sign(v)),'satisfied RUP row '+id);
  if(i+1===manifest.cover_rup.length)assert(left.length===0,'missing original contradiction');
  else {assert(left.length===1,'nonunit original row');variables[Math.abs(left[0])]=Math.sign(left[0]);}
  covered.push({id,unit:left[0]||0});
}
const outputs=[], components=new Set();
for(const [i,choice]of opts.entries()){
  const scope=guard.concat(opts.slice(0,i).map(x=>-x),choice), entries=manifest.roots.filter(r=>r.choice===choice);
  if(choice===129 || choice===201)assert(equal(entries.map(r=>r.split).sort((a,b)=>a-b),[-229,229]),'uncovered sign at 229');
  else assert(entries.length===1 && !entries[0].split,'uncovered option');
  for(const r of entries){
    assert(!components.has(r.component) && equal(r.guard,scope),'duplicate or incorrect ordered child');components.add(r.component);
    if(only && Number(only)!==r.component)continue;
    const s=sourceFor(r);assert(s.complete && test(s.guard,scope.concat(r.split?[r.split]:[])) && equal(s.guard,r.source_guard),'wrong implication');
    assert(s.sha===r.raw_sha256 && s.sha===hash(s.bytes) && s.nodes===r.nodes,'incorrect original witness hash');
    const q=audit(rows,s.guard,s.bytes);assert(!q.open.length && q.nodes===r.nodes && s.bytes.length===2*q.nodes,'incomplete underlying original witness');
    const proof={component:r.component,guard:s.guard,sha256:s.sha,nodes:q.nodes,conflicts:q.conflicts,forced:q.forced,branch:q.branch};
    fs.mkdirSync(out,{recursive:true});fs.writeFileSync(path.join(out,r.component+'.u16.gz'),zlib.gzipSync(s.bytes));
    fs.writeFileSync(path.join(out,r.component+'.json'),JSON.stringify(proof,null,2)+'\n');
    outputs.push(proof);console.log('Original component',r.component,q.nodes,q.conflicts,s.sha);
  }
}
assert(components.size===10,'wrong number of original cases');
if(!only){assert(outputs.length===10 && outputs.reduce((n,x)=>n+x.nodes,0)===7067329,'incorrect total');}
else assert(outputs.length===1,'unknown component '+only);
const summary={covered_original_1443:!only,signed_original_guard:guard,original_formula_sha256:hash(originalSource),native_ordinal_sum:outputs.reduce((n,x)=>n+x.nodes,0),derivation_rows:covered,components:outputs,whole_H4_proved:false};
fs.writeFileSync(path.join(out,'source-verification.json'),JSON.stringify(summary,null,2)+'\n');
console.log('VERIFIED ORIGINAL COMPONENTS',outputs.length,summary.native_ordinal_sum);
