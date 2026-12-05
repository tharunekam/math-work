#!/usr/bin/env node
'use strict';
const fs=require('node:fs'),path=require('node:path'),zlib=require('node:zlib'),crypto=require('node:crypto');
const {spawnSync}=require('node:child_process');
const [configFile,enginePath,formulaFile,rosterFile,outputRoot,secondText,thirdText,nativePath,publisher]=process.argv.slice(2);
const config=JSON.parse(fs.readFileSync(configFile)),hash=x=>crypto.createHash('sha256').update(x).digest('hex');
const fbytes=fs.readFileSync(formulaFile),rbytes=fs.readFileSync(rosterFile);
function check(ok,text){if(!ok)throw Error(text)}
check(hash(fbytes)===config.original_sha256&&hash(rbytes)===config.roster_sha256,'wrong frozen original');
const rawEngine=fs.readFileSync(enginePath,'utf8');check(hash(rawEngine)===config.engine_sha256,'wrong independently validated ordinal engine');
const slice=rawEngine.slice(rawEngine.indexOf('const search = '),rawEngine.indexOf('\nfunction sha('));check(slice.startsWith('const search = '),'engine framing');
const {search,audit}=new Function(slice+';return {search,audit}')();
const seed=JSON.parse(rbytes)[1242],rows=fbytes.toString().trimEnd().split('\n').slice(1).map(line=>line.trim().split(/\s+/).slice(0,-1).map(Number));
const watcher=function watched(rows){const n=278,w=Array.from({length:557},()=>[]),a=new Int16Array(rows.length),b=new Int16Array(rows.length),sing=[];for(let i=0;i<rows.length;i++){if(rows[i].length===1){sing.push(i);continue}a[i]=0;b[i]=1;w[n+rows[i][0]].push(i);w[n+rows[i][1]].push(i)}return function test(guard,hints=false){const st=new Int8Array(279),q=[],proof=[];let conflict=false;function set(l,id){const v=Math.abs(l),sign=Math.sign(l);if(st[v]===sign)return true;if(hints&&id>0)proof.push(id);if(st[v]===-sign){conflict=true;return false}st[v]=sign;q.push(l);return true}for(const l of guard)if(!set(l,0))break;for(const i of sing)if(!conflict&&!set(rows[i][0],i+1))break;for(let h=0;h<q.length&&!conflict;h++){const f=-q[h],list=w[n+f];for(let j=0;j<list.length;){const i=list[j],r=rows[i],swap=r[b[i]]===f,other=swap?a[i]:b[i],l=r[other];if(st[Math.abs(l)]*Math.sign(l)===1){j++;continue}let k=0;while(k<r.length&&(k===other||st[Math.abs(r[k])]*Math.sign(r[k])===-1))k++;if(k<r.length){if(swap)b[i]=k;else a[i]=k;w[n+r[k]].push(i);list[j]=list[list.length-1];list.pop();continue}if(!set(l,i+1))break;j++}}return{st,q,conflict,proof}}};
const makePrefix=function prefixGuard(base,p){const s=new Set(p),g=base.slice(),last=p.at(-1);for(let x=0;x<=last;x++){const physical=277-2*x;g.push(s.has(x)?physical:-physical)}return [...new Set(g)]};
function independentOriginal(formula){const n=278,edge=formula.filter(c=>c.every(x=>x>0)).map(c=>c.map(x=>x-1)),bit=Array.from({length:n},(_,i)=>1n<<BigInt(i)),neg=formula.filter(c=>c.every(x=>x<0)),mask=edge.map(c=>c.reduce((m,v)=>m|bit[v],0n)),pair=Array(n).fill(0n),triple=Array(n*n).fill(0n);let unit=0n;for(let r of neg){let c=r.map(x=>-x-1);if(c.length==1)unit|=bit[c[0]];else if(c.length==2){pair[c[0]]|=bit[c[1]];pair[c[1]]|=bit[c[0]]}else{if(c.length!=3)throw Error("arity");for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j)triple[c[i]*n+c[j]]|=bit[c[3-i-j]]}}
return function(raw,g){const words=raw.length/2;if(!Number.isInteger(words))throw Error("framing");let cursor=0,b=0,f=0,k=0,depth=0;const rs=[];function paint(bs,x){if(bs&bit[x])throw Error("illegal red");let y=bs|pair[x];for(let p of rs)y|=triple[x*n+p];return y}function visit(rm,bs){if(cursor>=words)throw Error("tree exhausted");const e=(raw[2*cursor]|raw[2*cursor+1]<<8)-1;cursor++;if(!edge[e]||(mask[e]&rm))throw Error("edge");let forks=0;depth=Math.max(depth,rs.length);for(let x of edge[e])if(!(bs&bit[x])){const bb=paint(bs,x);rs.push(x);visit(rm|bit[x],bb);rs.pop();bs|=bit[x];forks++}if(forks===0)k++;else if(forks===1)f++;else b++}
let blue=unit,red=0n;for(let x of g)if(x<0)blue|=bit[-x-1];for(let x of g)if(x>0){blue=paint(blue,x-1);rs.push(x-1);red|=bit[x-1]}const nr=rs.length;visit(red,blue);if(cursor!==words)throw Error("surplus tape");return{nodes:cursor,conflicts:k,forced:f,branch:b,maxdepth:depth-nr}}}

const bc=watcher(rows),original=independentOriginal(rows);
const second=Number(secondText),third=Number(thirdText),root=[1,second,third],directory=path.resolve(outputRoot,'third-'+root.join('-'));
const rowIds=new Map(rows.map((q,i)=>[q.join(','),i+1]));
const statePath=path.join(directory,'state.json'),sources=path.join(directory,'tapes');
const requestedKey=root.join('-');check(config.assigned.flat().some(q=>q.join('-')===second+'-'+third),'unassigned source');
fs.mkdirSync(sources,{recursive:true});
function fullGuard(p,tail=false){
  const g=makePrefix(seed,p);
  if(tail)for(let x=p.at(-1)+1;x<=138;x++)g.push(-(277-2*x));
  return [...new Set(g)];
}
function key(p,tail){return p.join('-')+(tail?'E':'')}
function validateRup(g,proof){
  const A=new Set(g);if(g.some(l=>A.has(-l))){check(proof.length===0,'invalid inconsistent cube');return}
  for(let i=0;i<proof.length;i++){
    const c=rows[proof[i]-1];check(c&&!c.some(x=>A.has(x)),'satisfied source hint');
    const open=c.filter(v=>!A.has(-v));
    if(!open.length){check(i+1===proof.length,'surplus hint');return}
    check(open.length===1,'nonunit source');A.add(open[0]);
  }
  throw Error('original RUP did not close');
}
function checkBundle(record,node){
  const file=path.join(sources,record.file),gz=fs.readFileSync(file),raw=zlib.gunzipSync(gz);
  check(hash(gz)===record.gz_sha256&&hash(raw)===record.raw_sha256,'corrupt durable proof');
  const v=original(raw,fullGuard(node.p,node.tail));
  check(v.nodes===record.words&&v.conflicts===record.conflicts,'independent original ordinal mismatch');
}
let state;
if(fs.existsSync(statePath)){
  state=JSON.parse(fs.readFileSync(statePath));
  check(state.root.join('-')===requestedKey&&state.original_sha256===config.original_sha256&&state.roster_sha256===config.roster_sha256,'foreign state');
  for(const node of Object.values(state.nodes)){
    if(node.kind==='ap')checkBundle(node.bundle,node);
    if(node.kind==='rup')validateRup(fullGuard(node.p,node.tail),node.hints);
  }
  const retry=Object.entries(state.nodes).filter(([,n])=>n.kind==='capped');
  for(const [id,n] of retry){delete state.nodes[id];state.pending.push({p:n.p,tail:n.tail,previous_cap:n.cap})}
}else state={root,canonical:1242,original_sha256:config.original_sha256,roster_sha256:config.roster_sha256,nodes:{},pending:[{p:root,tail:false}],whole_1242:false};
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function children(p){
  const last=p.at(-1),limit=Math.min(last+17,138),list=[];
  for(let v=last+1;v<=limit;v++)list.push({p:p.concat(v),tail:false});
  if(limit<last+17)list.push({p:p.slice(),tail:true});
  return list;
}
function validCover(p,childrenNodes){
  const branches=children(p);check(equal(branches.map(n=>key(n.p,n.tail)),childrenNodes),'disjoint cover order');
  const fixed=new Set(fullGuard(p));const cells=[];
  for(const ch of branches){
    const g=fullGuard(ch.p,ch.tail),unknown=g.filter(l=>!fixed.has(l));
    if(ch.tail){check(!unknown.length,'terminal-blue remainder');return null}
    const l=277-2*ch.p.at(-1);check(equal(unknown,[l]),'signed cut is not a unit');fixed.add(-l);cells.push(l);
  }
  const id=rowIds.get(cells.sort((a,b)=>a-b).join(','));check(id&&cells.length===17,'not an original AP row');return id;
}
function indexedStatus(){
  const used=new Set();
  function visit(id){
    const n=state.nodes[id];if(!n)return false;
    check(!used.has(id),'cycle or shared prefix');used.add(id);
    if(n.kind==='rup'||n.kind==='ap')return true;
    if(n.kind!=='split')return false;
    check(n.row===validCover(n.p,n.children),'wrong original cut');let result=true;
    for(const child of n.children)if(!visit(child))result=false;
    return result;
  }
  const complete=visit(requestedKey);check(used.size===Object.keys(state.nodes).length,'orphan source node');
  return complete;
}
const start=Date.now(),deadline=start+Number(process.env.THIRD_MINUTES||57)*60000;let last=start,edits=0;
function save(force){
  if(!edits&&fs.existsSync(statePath))return;
  state.complete=indexedStatus();
  state.counts={ap:0,rup:0,split:0,capped:0,words:0};
  for(const n of Object.values(state.nodes)){
    if(n.kind in state.counts)state.counts[n.kind]++;
    if(n.kind==='ap')state.counts.words+=n.bundle.words;
  }
  state.updated=new Date().toISOString();
  fs.writeFileSync(statePath+'.tmp',JSON.stringify(state,null,2)+'\n');fs.renameSync(statePath+'.tmp',statePath);
  if(publisher){const z=spawnSync('python3',[publisher,'publish',directory],{stdio:'inherit'});check(z.status===0,'durable checkpoint failed')}
  console.log('SOURCE CHECKPOINT',requestedKey,JSON.stringify(state.counts),'pending',state.pending.length,'complete',state.complete);
  edits=0;last=Date.now();
}
function checkedTape(node,raw,reportedConflicts,producer){
  const signed=fullGuard(node.p,node.tail),obs=original(raw,signed);
  check(obs.nodes*2===raw.length&&obs.conflicts===reportedConflicts,'producer/replay disagreement');
  const name=key(node.p,node.tail)+'.u16.gz',packed=zlib.gzipSync(raw,{level:9});
  fs.writeFileSync(path.join(sources,name),packed);
  return {file:name,words:obs.nodes,conflicts:obs.conflicts,raw_sha256:hash(raw),gz_sha256:hash(packed),producer};
}
function trySource(node,cap,jsFirst){
  const g=fullGuard(node.p,node.tail),temporary=path.join(directory,'working.u16');
  if(jsFirst){
    const q=search(rows,g,cap);
    if(q.model)return {model:q.model};
    if(!q.capped){const raw=Buffer.alloc(2*q.used);q.words.forEach((v,i)=>raw.writeUInt16LE(v,2*i));return {bundle:checkedTape(node,raw,q.conflicts,'archived-original-lookahead')}}
    return {};
  }
  const z=spawnSync(nativePath,[formulaFile,temporary,String(cap),...g.map(String)],{encoding:'utf8'});
  check(!z.error&&[0,10,20].includes(z.status),'native source error '+z.stderr);
  if(z.status===10){const model=z.stdout.trim().split('\n').at(-1).trim().split(/\s+/).map(Number);fs.rmSync(temporary,{force:true});return {model}}
  if(z.status===0){fs.rmSync(temporary,{force:true});return {}}
  const match=z.stdout.match(/visits=(\d+) conflict=(\d+)/);check(match,'native observations');
  const raw=fs.readFileSync(temporary);fs.rmSync(temporary,{force:true});check(raw.length===2*Number(match[1]),'bad source output length');
  return {bundle:checkedTape(node,raw,Number(match[2]),'original-C-producer')};
}
while(state.pending.length&&Date.now()<deadline){
  const node=state.pending.pop(),id=key(node.p,node.tail);
  check(!state.nodes[id],'duplicate worker queue entry');
  const g=fullGuard(node.p,node.tail),unit=bc(g,true);
  if(unit.conflict){validateRup(g,unit.proof);state.nodes[id]={...node,kind:'rup',hints:unit.proof};edits++}
  else{
    const depth=node.p.length;
    const cap=node.previous_cap?node.previous_cap*2:(node.tail?500000:(depth<=3?360000:depth===4?200000:depth===5?155000:105000));
    let found=trySource(node,cap,depth>=5);
    if(!found.bundle&&!found.model&&(depth>=8||node.tail))found=trySource(node,cap*2,depth<5);
    if(found.model){
      const m=new Set(found.model);check(rows.every(c=>c.some(l=>m.has(Math.abs(l))===(l>0)))&&g.every(l=>m.has(Math.abs(l))===(l>0)),'invalid countermodel');
      state.nodes[id]={...node,kind:'model',red:found.model};edits++;save(true);break;
    }
    if(found.bundle)state.nodes[id]={...node,kind:'ap',bundle:found.bundle};
    else if(node.tail)state.nodes[id]={...node,kind:'capped',cap};
    else{
      const cc=children(node.p),ids=cc.map(n=>key(n.p,n.tail)),row=validCover(node.p,ids);
      state.nodes[id]={...node,kind:'split',children:ids,row,original_budget:cap};
      state.pending.push(...cc.reverse());
    }
    edits++;
  }
  if(Date.now()-last>=11*60000||edits>=1800)save(false);
}
save(true);
if(state.complete)console.log('COMPLETE ORIGINAL 1242 SUBTREE',requestedKey,'words',state.counts.words);
