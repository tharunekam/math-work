#!/usr/bin/env node
'use strict';

// Each word is the positive original-clause ordinal. A bounded tape is a
// depth-first proof prefix; its omitted children remain explicit signed goals.
const fs = require('node:fs');
const path = require('node:path');
const crypto = require('node:crypto');
const zlib = require('node:zlib');
const {spawnSync} = require('node:child_process');
const search = function searchOriginal(rows,guard,limit){
  const N=278, cellWords=Math.ceil(N/32);
  const positive=rows.filter(r=>r[0]>0).map(r=>r.map(x=>x-1));
  const count=positive.length, edgeWords=Math.ceil(count/32);
  const pairs=Array.from({length:N},()=>[]), thirds=Array.from({length:N*N},()=>[]);
  for(const row of rows){
    if(row[0]>0) continue;
    const r=row.map(x=>-x-1);
    if(r.length===2){pairs[r[0]].push(r[1]);pairs[r[1]].push(r[0])}
    if(r.length===3)for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j)thirds[r[i]*N+r[j]].push(r[3-i-j]);
  }
  const incidence=new Uint32Array(N*edgeWords), masks=new Uint32Array(count*cellWords);
  function indexEdges(edges){
    incidence.fill(0);masks.fill(0);
    for(let i=0;i<edges.length;i++)for(const x of edges[i]){
      masks[i*cellWords+(x>>>5)]|=1<<(x&31);
      incidence[x*edgeWords+(i>>>5)]|=1<<(i&31);
    }
  }
  const states=Array.from({length:N+1},()=>({blue:new Uint32Array(cellWords),needed:new Uint32Array(edgeWords),reds:[],pool:[]}));
  function initialNeeded(state){
    state.needed.fill(0xffffffff);
    if(count%32)state.needed[edgeWords-1]=2**(count%32)-1;
  }
  function markBlue(state,x){state.blue[x>>>5]|=1<<(x&31)}
  function markRed(state,x){
    for(const v of pairs[x])markBlue(state,v);
    for(let k=0;k<edgeWords;k++)state.needed[k]&=~incidence[x*edgeWords+k];
    for(const y of state.reds)for(const z of thirds[x*N+y])markBlue(state,z);
    state.reds.push(x);
  }
  function childOf(target,parent,x){
    target.blue.set(parent.blue);
    target.needed.set(parent.needed);
    target.reds=parent.reds.slice();
    markRed(target,x);
  }
  const root=states[0];indexEdges(positive);initialNeeded(root);
  for(const row of rows)if(row.length===1&&row[0]<0)markBlue(root,-row[0]-1);
  for(const v of guard)if(v<0)markBlue(root,-v-1);
  for(const v of guard)if(v>0){
    const x=v-1;
    if(root.blue[x>>>5]&(1<<(x&31)))throw Error("contradictory input reds");
    markRed(root,x);
  }
  function popcount(v){v-=(v>>>1)&0x55555555;v=(v&0x33333333)+((v>>>2)&0x33333333);return(((v+(v>>>4))&0x0f0f0f0f)*0x01010101)>>>24}
  function width(i,state,stop){
    let size=0;
    for(let j=0;j<cellWords;j++){size+=popcount(masks[i*cellWords+j]&~state.blue[j]);if(size>stop)break}
    return size;
  }
  const score=new Int32Array(N),already=new Set(root.reds);
  for(let x=0;x<N;x++){
    if(already.has(x)||(root.blue[x>>>5]&(1<<(x&31)))){score[x]=-1;continue}
    const probe=states[1];childOf(probe,root,x);let total=0;
    for(let k=0;k<edgeWords;k++){
      let bits=probe.needed[k];
      while(bits){
        const low=bits&-bits,i=32*k+31-Math.clz32(low);bits^=low;
        const w=width(i,probe,3);
        if(w<4)total+=[32768,256,16,1][w];
      }
    }
    score[x]=total;
  }
  const order=positive.map((edge,i)=>{
    const s=edge.map(x=>score[x]).filter(x=>x>=0);
    return [i,s.length?0:1,s.length?-Math.min(...s):0,s.length?-s.reduce((a,b)=>a+b,0)/s.length:0];
  }).sort((a,b)=>a[1]-b[1]||a[2]-b[2]||a[3]-b[3]||b[0]-a[0]).map(v=>v[0]);
  const edges=order.map(i=>positive[i]);indexEdges(edges);initialNeeded(root);
  for(const x of root.reds)for(let k=0;k<edgeWords;k++)root.needed[k]&=~incidence[x*edgeWords+k];
  let used=0,conflicts=0,model=null,capped=false;
  const tape=new Uint16Array(limit);
  function walk(depth){
    if(used===limit){capped=true;return}
    const state=states[depth];
    let best=-1,minimum=99,nextPool=state.pool;
    for(const i of state.pool){
      if(!(state.needed[i>>>5]&(1<<(i&31))))continue;
      const w=width(i,state,2);
      if(w===0){best=i;minimum=0;break}
      if(w<=2&&w<minimum){best=i;minimum=w}
    }
    if(minimum>2){
      nextPool=[];
      find:for(let k=0;k<edgeWords;k++){
        let bits=state.needed[k];
        while(bits){
          const low=bits&-bits,i=32*k+31-Math.clz32(low);bits^=low;
          const w=width(i,state,Math.max(4,minimum));
          if(w<=4)nextPool.push(i);
          if(w<minimum){best=i;minimum=w;if(!w)break find}
        }
      }
    }
    if(best<0){model=state.reds.map(x=>x+1);return}
    tape[used++]=order[best]+1;
    if(!minimum){conflicts++;return}
    for(const x of edges[best]){
      if(state.blue[x>>>5]&(1<<(x&31)))continue;
      const child=states[depth+1];
      childOf(child,state,x);child.pool=nextPool;
      walk(depth+1);
      if(model||capped)return;
      markBlue(state,x);
    }
  }
  walk(0);
  return {words:tape.subarray(0,used),used,conflicts,model,capped};
};
const audit = function audit(rows,g,raw){const P=rows.filter(r=>r[0]>0),bits=Array.from({length:279},(_,i)=>1n<<BigInt(i)),pair=Array(279).fill(0n),tri=Array.from({length:279},()=>Array(279).fill(0n));let blue=0n;for(const c of rows)if(c[0]<0){const a=c.map(x=>-x);if(a.length===1)blue|=bits[a[0]];else if(a.length===2){pair[a[0]]|=bits[a[1]];pair[a[1]]|=bits[a[0]]}else for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j)tri[a[i]][a[j]]|=bits[a[3-i-j]]}const masks=P.map(r=>r.reduce((m,x)=>m|bits[x],0n)),reds=[],suffix=[],open=[];let rm=0n;for(const x of g)if(x<0)blue|=bits[-x];function redNext(b,x){if(b&bits[x])throw Error('red already blue');b|=pair[x];for(const y of reds)b|=tri[x][y];return b}for(const x of g)if(x>0){blue=redNext(blue,x);rm|=bits[x];reds.push(x)}let at=0,conflicts=0,forced=0,branch=0;function walk(b,r){if(2*at===raw.length){open.push(suffix.slice());return}const e=(raw[at*2]|raw[at*2+1]<<8)-1;at++;if(!P[e]||masks[e]&r)throw Error('bad ordinal');let width=0,position=suffix.length;for(const x of P[e]){if(b&bits[x])continue;width++;const child=redNext(b,x);reds.push(x);suffix.push(x);walk(child,r|bits[x]);reds.pop();suffix.pop();suffix.push(-x);b|=bits[x]}suffix.length=position;if(!width)conflicts++;else if(width===1)forced++;else branch++}walk(blue,rm);if(2*at!==raw.length)throw Error('trailing source');return{nodes:at,conflicts,forced,branch,open}};

function sha(bytes) { return crypto.createHash('sha256').update(bytes).digest('hex'); }
function readJson(file) { return JSON.parse(fs.readFileSync(file)); }
function same(a, b) { if (JSON.stringify(a) !== JSON.stringify(b)) throw Error('data mismatch'); }
function readParts(dir, parts) {
  return Buffer.concat(parts.map(record => {
    if (path.basename(record.file) !== record.file) throw Error('invalid archive filename');
    const data = fs.readFileSync(path.join(dir, record.file));
    if (data.length !== record.bytes || sha(data) !== record.sha256) throw Error(record.file);
    return data;
  }));
}
function loadInputs(directory, formulaPath, rosterPath) {
  const original = fs.readFileSync(formulaPath);
  if (sha(original) !== '0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729') throw Error('formula');
  const source = original.toString().split(/\r?\n/).filter(x => /^-?\d/.test(x)).map(x => x.trim().split(/\s+/).map(Number).slice(0,-1));
  const roster = fs.readFileSync(rosterPath);
  if (sha(roster) !== '31ddc2388f82da684bd318eb6a72f0dea6234ed5b0713b3db427735db9c6a612') throw Error('roster');
  const guard = JSON.parse(roster)[1508];
  const proofs = new Map();
  function accept(record, tape) {
    if (proofs.has(record.path) || tape.length !== 2*record.nodes || sha(tape) !== record.sha256) throw Error('invalid fragment '+record.path);
    const checked = audit(source, record.guard, tape);
    if (checked.nodes !== record.nodes || checked.conflicts !== record.conflicts ||
        checked.forced !== record.forced || checked.branch !== record.branch) throw Error('wrong geometric counts '+record.path);
    same(checked.open, record.pending.map(x => x.suffix));
    same(record.completed, checked.open.length === 0);
    proofs.set(record.path, {record, tape});
  }
  const root = readJson(path.join(directory,'root.json'));
  same(guard,root.guard);
  accept(root,readParts(directory,root.parts));
  for (const file of ['wave1','wave2-deep','wave2-nine-ten']) {
    const archive = readJson(path.join(directory,file+'.json'));
    const data = readParts(directory,archive.pack_parts);
    if (sha(data) !== archive.pack_sha256) throw Error('damaged pack '+file);
    let expected = 0;
    for (const r of archive.children || archive.results) {
      if (r.byte_offset !== expected) throw Error('out-of-order pack');
      accept(r,data.subarray(r.byte_offset,r.byte_offset+r.byte_count));
      expected += r.byte_count;
    }
    if (expected !== data.length) throw Error('leftover pack bytes');
  }
  return {source, guard, proofs, accept};
}
function frontier(scope) {
  const result = [];
  function walk(point, guard) {
    const item = scope.proofs.get(point);
    if (!item) { result.push({point, guard}); return; }
    same(item.record.guard,guard);
    for (const [i,v] of item.record.pending.entries()) walk(point+'.'+i,guard.concat(v.suffix));
  }
  walk('r',scope.guard);
  return result;
}
function makeRecord(scope, point, guard, raw) {
  if (!raw.length || raw.length%2) throw Error('invalid solver output');
  const c = audit(scope.source,guard,raw);
  return {path:point,guard,nodes:c.nodes,conflicts:c.conflicts,forced:c.forced,branch:c.branch,
          completed:c.open.length===0,pending:c.open.map(suffix=>({suffix})),sha256:sha(raw)};
}
function redClosureSize(rows,guard) {
  const state=new Int8Array(279);
  for(const x of guard) state[Math.abs(x)]=Math.sign(x);
  for(;;){
    let changed=false;
    for(const clause of rows){
      let sat=false, left=0, unknown=0;
      for(const v of clause){
        const value=state[Math.abs(v)]*Math.sign(v);
        if(value>0){sat=true;break}
        if(value===0){left++;unknown=v;}
      }
      if(sat||left>1)continue;
      if(!left)return -1;
      state[Math.abs(unknown)]=Math.sign(unknown);changed=true;
    }
    if(!changed)return state.filter(x=>x===1).length;
  }
}
function solve(scope, formulaPath, solver, out, index, count) {
  fs.mkdirSync(out,{recursive:true});
  const goals=frontier(scope); if(goals.length!==90)throw Error('unexpected initial open count '+goals.length);
  const queue=goals.filter((_,i)=>i%count===index), selected=queue.map(s=>s.point), records=[];
  queue.sort((a,b)=>Number(b.point.startsWith('r.26.7.'))-Number(a.point.startsWith('r.26.7.')));
  let total=0;
  const deadline=Date.now()+90*60*1000;
  while(queue.length && Date.now()<deadline){
    const {point,guard}=queue.shift(), file=path.join(out,point+'.u16'); let raw, method, status;
    if(point.startsWith('r.26.7.') && point.split('.').length===4){
      const replay=search(scope.source,guard,100000);
      if(replay.model||replay.capped)throw Error('deterministic prior source reconstruction failed '+point);
      raw=Buffer.from(replay.words.buffer,replay.words.byteOffset,replay.words.byteLength);
      method='reconstruct 21 previously observed exact original fragments';status=20;
    }else if(point.split('.').length===3 && redClosureSize(scope.source,guard)===8){
      const replay=search(scope.source,guard,140000);
      if(replay.model)throw Error('possible original model '+point);
      raw=Buffer.from(replay.words.buffer,replay.words.byteOffset,replay.words.byteLength);
      method='reconstruct interrupted eight-red continuation with exact stored algorithm';status=replay.capped?0:20;
    }else{
      const pr=spawnSync(solver,[formulaPath,file,'8000000',...guard.map(String)],{encoding:'utf8',timeout:400000,maxBuffer:8*1024*1024});
      if(pr.error && pr.error.code!=='ETIMEDOUT')throw pr.error;
      status=pr.error?124:pr.status;
      if(status===10)throw Error('possible model '+point+' '+pr.stdout);
      if(![0,20,124].includes(status))throw Error('native failure '+point+' '+status+' '+pr.stderr);
      if(fs.existsSync(file) && fs.statSync(file).size){
        raw=fs.readFileSync(file);fs.unlinkSync(file);method='pinned original C walk';
      }else{
        if(status===20)throw Error('native UNSAT missing its certificate '+point);
        const replay=search(scope.source,guard,220000);
        if(replay.model)throw Error('possible original model '+point);
        raw=Buffer.from(replay.words.buffer,replay.words.byteOffset,replay.words.byteLength);
        method='retained deterministic source prefix after bounded native search';status=replay.capped?0:20;
      }
    }
    const record=makeRecord(scope,point,guard,raw);
    if(status===20&&!record.completed)throw Error('false native completion '+point);
    const zipped=zlib.gzipSync(raw,{level:6});record.file=point+'.u16.gz';record.compressed_sha256=sha(zipped);
    record.method=method;record.producer_exit=status;
    fs.writeFileSync(path.join(out,record.file),zipped);
    records.push(record);total+=record.nodes;
    for(const [i,slot] of record.pending.entries())queue.push({point:point+'.'+i,guard:guard.concat(slot.suffix)});
    fs.writeFileSync(path.join(out,'shard.json'),JSON.stringify({index,count,selected,records,open_queue:queue,words:total}));
    console.log(JSON.stringify({point,nodes:record.nodes,conflicts:record.conflicts,complete:record.completed,remaining:queue.length}));
  }
}
function join(scope,parts,out){
  fs.mkdirSync(out,{recursive:true});
  const claimed=new Set(), completed=[];
  for(const dir of parts){
    const data=readJson(path.join(dir,'shard.json'));
    for(const p of data.selected){if(claimed.has(p))throw Error('duplicate input');claimed.add(p);}
    for(const rec of data.records){
      if(path.basename(rec.file)!==rec.file)throw Error('bad shard filename');
      const zip=fs.readFileSync(path.join(dir,rec.file));if(sha(zip)!==rec.compressed_sha256)throw Error('damaged worker output');
      const raw=zlib.gunzipSync(zip);scope.accept(rec,raw);completed.push(rec.path);
    }
  }
  if(claimed.size!==90)throw Error('missing initial shard scope');
  const originals=frontier(loadInputs(directory,formula,roster));
  same([...claimed].sort(),originals.map(x=>x.point).sort());
  const open=frontier(scope), pieces=[];
  function flatten(point){
    const node=scope.proofs.get(point);if(!node)throw Error('incomplete flatten');
    pieces.push(node.tape);for(let i=0;i<node.record.pending.length;i++)flatten(point+'.'+i);
  }
  const receipt={id:1508,guard:scope.guard,complete:!open.length,open,authenticated_fragments:scope.proofs.size,
    new_fragments:completed,source_sha256:'0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729',
    roster_sha256:'31ddc2388f82da684bd318eb6a72f0dea6234ed5b0713b3db427735db9c6a612',whole_H4_proved:false};
  const recovered21=completed.filter(p=>p.startsWith('r.26.7.') && p.split('.').length===4);
  receipt.recreated_21={count:recovered21.length,words:recovered21.reduce((n,p)=>n+scope.proofs.get(p).record.nodes,0),previously_observed_words:135212};
  if((!open.length && recovered21.length!==21) || (recovered21.length===21 && receipt.recreated_21.words!==135212))throw Error('recreated scopes differ from original observed counts');
  if(!open.length){
    flatten('r');const raw=Buffer.concat(pieces),checked=audit(scope.source,scope.guard,raw);
    if(checked.open.length||checked.nodes*2!==raw.length)throw Error('joined source certificate incomplete');
    receipt.replay=checked;receipt.raw_sha256=sha(raw);
    const packed=zlib.gzipSync(raw,{level:6});receipt.gzip_sha256=sha(packed);receipt.parts=[];
    for(let i=0;i<packed.length;i+=12*1024*1024){
      const part=packed.subarray(i,i+12*1024*1024),name='1508.u16.gz.part'+receipt.parts.length;
      fs.writeFileSync(path.join(out,name),part);receipt.parts.push({name,bytes:part.length,sha256:sha(part)});
    }
  }else{
    for(const dir of parts){const dst=path.join(out,path.basename(dir));fs.cpSync(dir,dst,{recursive:true});}
  }
  fs.writeFileSync(path.join(out,'final.json'),JSON.stringify(receipt,null,2)+'\n');
  console.log(JSON.stringify({id:1508,completed:receipt.complete,open:open.length,nodes:receipt.replay?.nodes,sha256:receipt.raw_sha256}));
}
const [mode, directory, formula, roster, ...args]=process.argv.slice(2);
const scope=loadInputs(directory,formula,roster);
if(mode==='solve')solve(scope,formula,args[0],args[1],Number(args[2]),Number(args[3]));
else if(mode==='join')join(scope,args.slice(1),args[0]);
else throw Error('unknown mode');
