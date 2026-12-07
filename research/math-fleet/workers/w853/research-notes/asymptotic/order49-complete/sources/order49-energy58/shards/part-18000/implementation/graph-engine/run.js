'use strict';
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto'),os=require('node:os');
const n=49,L=44,from=k=>fs.readFileSync(path.join(__dirname,k),'utf8'),get=k=>JSON.parse(from(k)),mod=s=>{const m={exports:{}};new Function('module',s)(m);return m.exports;},hash=s=>crypto.createHash('sha256').update(s).digest('hex');
const same=(a,b,label)=>{if(JSON.stringify(a)!==JSON.stringify(b))throw Error('mismatch '+label);};
const model=()=>mod(from('stream.js')).factory(k=>from('engine/'+k),L);
const layer=mod(from('batch.js')),pool=mod(from('pool.js')),id=j=>String(j).padStart(3,'0');
function safeInteger(v,min,max,name){if(!Number.isSafeInteger(v)||v<min||v>max)throw Error('invalid '+name+': '+v);return v;}
function atomic(k,v){const temp=k+'.'+process.pid+'.tmp';fs.writeFileSync(temp,JSON.stringify(v)+'\n');fs.renameSync(temp,k);}
function checked(p){let cap=Math.abs(p.base);let mx=0;if(!Number.isSafeInteger(p.base)||p.cost.length!==n)throw Error('bad support');for(const a of p.cost){if(a.length!==n)throw Error('bad cost width');for(const x of a){if(!Number.isSafeInteger(x))throw Error('unsafe cost');mx=Math.max(mx,Math.abs(x));}}if(!Number.isSafeInteger(cap+n*mx))throw Error('unsafe score bound');return p;}
function prepare(dir,count,extra,full=true){
 safeInteger(count,1,256,'shard count');safeInteger(extra,0,445,'extra count');if(fs.existsSync(path.join(dir,'manifest.json')))throw Error('prepare directory already has a completed manifest');fs.mkdirSync(dir,{recursive:true});
 if(full){const base='engine/kernel/inputs/';mod(from(base+'verify-inputs.js')).verify(k=>from(base+k));}
 const sc=model().scalar(),M=model(),standard=M.standard(),sources=M.seedList(),refs=standard.slice();
 same(standard,get('bank/baseline/initial.json'),'11 standards');same(sources,get('bank/baseline/centres.json'),'113 centers');for(let j=0;j<sources.length;j+=8){const a=M.seeds(j,j+8);same(a,get('bank/part-'+j+'/planes-'+j+'.json'),'slope block '+j);refs.push(...a);}
 const cand=get('candidates/projected.json'),ranked=pool.rank(cand);if(extra>ranked.length)throw Error('too many extra supports');const ps=pool.chunk(M,cand,0,extra).map(checked);
 const threshold=Number(BigInt(L)*1000000000n/(256n*BigInt(n*n))),cross=ps.map(()=>[0,null]),handles=[],digests=[],sizes=Array(count).fill(0),global=crypto.createHash('sha256');let remaining=0,graphCount=0;
 for(let j=0;j<count;j++){handles.push(fs.openSync(path.join(dir,'words-'+id(j)+'.ndjson'),'w'));digests.push(crypto.createHash('sha256'));}
 let result;
 try{result=M.search(sc,refs,(_f,w,idx)=>{if(idx!==graphCount++)throw Error('word ordinal');const line=JSON.stringify(w)+'\n';global.update(line);
  for(let j=0;j<ps.length;j++){const p=ps[j];let v=p.base;for(let k=0;k<w.length;k+=2)v+=p.cost[w[k]][w[k+1]];if(v>threshold){cross[j][0]++;if(cross[j][1]===null||v<cross[j][1])cross[j][1]=v;return;}}
  const slot=remaining++%count;fs.writeSync(handles[slot],line);digests[slot].update(line);sizes[slot]++;
 });}finally{for(const fd of handles)fs.closeSync(fd);}
 if(result.count!==graphCount||remaining+cross.reduce((s,a)=>s+a[0],0)!==graphCount||sizes.reduce((s,v)=>s+v,0)!==remaining)throw Error('graph conservation');
 const manifest={n,L,shardCount:count,extra,standard:refs.length,graphCount,remaining,graphSHA256:global.digest('hex'),stats:result.stats,scalarSHA256:hash(JSON.stringify(sc)),extraCoverage:cross,shards:sizes.map((size,index)=>({index,size,sha256:digests[index].digest('hex')}))};atomic(path.join(dir,'manifest.json'),manifest);return manifest;
}
function loadWords(dir,slot,m){
 safeInteger(slot,0,m.shardCount-1,'slot');const raw=fs.readFileSync(path.join(dir,'words-'+id(slot)+'.ndjson'),'utf8'),item=m.shards[slot];if(hash(raw)!==item.sha256)throw Error('word digest');
 const words=raw.length?raw.trimEnd().split('\n').map(line=>{const a=JSON.parse(line),v=Array.from({length:n},(_,j)=>j);for(let k=0;k<a.length;k+=2)v[a[k]]=a[k+1];
  if(v[0]!==0||new Set(v).size!==n||v.some(x=>!Number.isSafeInteger(x)||x<0||x>=n)||v.reduce((t,x,j)=>t+(x-j)**2,0)!==L)throw Error('invalid band permutation');return v;}):[];if(words.length!==item.size)throw Error('shard size');return words;
}
function runShard(dir,slot,budget=Infinity,checkOnly=false){
 const manifestFile=path.join(dir,'manifest.json'),manifestRaw=fs.readFileSync(manifestFile,'utf8'),m=JSON.parse(manifestRaw);if(m.n!==n||m.L!==L)throw Error('wrong graph scope');
 const words=loadWords(dir,slot,m),weight=m.shards[slot].sha256,fp=hash(manifestRaw),stateName=path.join(dir,'shard-'+id(slot)+'.json'),M=model();
 let pending=words.map((_,j)=>j),receipts=[],firstUnresolved=null;
 if(fs.existsSync(stateName)){const st=JSON.parse(fs.readFileSync(stateName,'utf8'));same([st.n,st.L,st.shard,st.wordSHA256,st.manifestSHA256],[n,L,slot,weight,fp],'prior scope');for(const rows of st.batches){if(!rows.length)throw Error('empty witness batch');const y=layer.step(M,n,L,words,pending,rows.length);same(rows,y.rows,'prior supporting layer');pending=y.pending;receipts.push(rows);}
  same(st.pending,pending,'prior pending indices');const expectedStatus=!pending.length?'complete':st.firstUnresolved!==null?'unresolved':'partial';if(st.status!==expectedStatus||(!pending.length&&st.firstUnresolved!==null))throw Error('prior status mismatch');if(st.status==='unresolved'){const y=layer.step(M,n,L,words,pending,1);if(y.firstUnresolved!==st.firstUnresolved)throw Error('prior failed index');firstUnresolved=y.firstUnresolved;}
 }else if(checkOnly)throw Error('missing completed shard '+slot);
 if(checkOnly&&pending.length)throw Error('unresolved shard '+slot+' with '+pending.length+' words');
 let used=0;function record(){const value={n,L,shard:slot,wordSHA256:weight,manifestSHA256:fp,batches:receipts,pending,firstUnresolved,status:!pending.length?'complete':firstUnresolved!==null?'unresolved':'partial'};atomic(stateName,value);return value.status;}
 if(!checkOnly){record();while(pending.length&&firstUnresolved===null&&used<budget){const y=layer.step(M,n,L,words,pending,12);if(y.rows.length)receipts.push(y.rows);pending=y.pending;firstUnresolved=y.firstUnresolved;used++;record();console.log(JSON.stringify({n,L,slot,used,left:pending.length,firstUnresolved}));}}
 return {n,L,slot,initial:words.length,remaining:pending.length,firstUnresolved,planes:receipts.reduce((s,a)=>s+a.length,0),minimum:receipts.flat().reduce((a,v)=>a===null||BigInt(v[3])<BigInt(a)?v[3]:a,null),complete:!pending.length};
}
function checkAll(dir){const old=JSON.parse(fs.readFileSync(path.join(dir,'manifest.json'),'utf8')),fresh=fs.mkdtempSync(path.join(os.tmpdir(),'w853-49-44-'));try{const calc=prepare(fresh,old.shardCount,old.extra,true);same(calc,old,'complete raw input and graph');const slots=[];for(let j=0;j<calc.shardCount;j++)slots.push(runShard(dir,j,0,true));if(slots.some(r=>!r.complete)||slots.reduce((s,r)=>s+r.initial,0)!==calc.remaining)throw Error('incomplete cover');return {n,L,complete:true,graph:calc.graphCount,auxiliary:calc.graphCount-calc.remaining,terminal:calc.remaining,slots};}finally{fs.rmSync(fresh,{recursive:true,force:true});}}
module.exports={prepare,runShard,checkAll};
if(require.main===module){const [mode,dir,a,b]=process.argv.slice(2);if(!dir)throw Error('expected prepare|shard|check-shard|check-all DIRECTORY');let result;if(mode==='prepare')result=prepare(dir,Number(a||64),Number(b||64),true);else if(mode==='shard'||mode==='check-shard'){if(a===undefined)throw Error('shard index required');result=runShard(dir,Number(a),b===undefined?Infinity:safeInteger(Number(b),0,10000000,'batch budget'),mode==='check-shard');}else if(mode==='check-all')result=checkAll(dir);else throw Error('unknown operation');console.log(JSON.stringify(result));if((mode==='shard'||mode==='check-shard')&&!result.complete)process.exitCode=2;}
