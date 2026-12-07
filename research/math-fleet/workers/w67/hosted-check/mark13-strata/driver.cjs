'use strict';
const fs = require('node:fs');
const path = require('node:path');
const cp = require('node:child_process');
const crypto = require('node:crypto');
const assert = require('node:assert/strict');
const zlib = require('node:zlib');

const task = __dirname;
const output = path.resolve('output');
const leaves = path.resolve('leaves');
const inputs = name => path.join(task, 'inputs', name);
const read = file => fs.readFileSync(file);
const json = file => JSON.parse(read(file));
const sha = bytes => crypto.createHash('sha256').update(bytes).digest('hex');
const git = args => cp.execFileSync('git', args, {encoding:'utf8'}).trim();
const head = git(['rev-parse','HEAD']);
const request = json(path.join(task,'request.json'));
const rel = path.relative(process.cwd(),task).split(path.sep).join('/');
const counts = {low:10828, common:153, known:14155};
for (const [name,oid] of Object.entries(request.trees)) {
  assert.equal(git(['rev-parse',head+':'+rel+'/inputs/'+name]),oid);
}
assert.deepEqual(request.counts, counts);
assert.equal(request.shards,8);
const physical = require(path.join(inputs('known'),'physical.cjs'));
const envelope = require(path.join(inputs('known'),'refinements.cjs'));
const common = require(path.join(inputs('common'),'generate.cjs'));
const terminal = require(path.join(inputs('terminal'),'terminal.cjs'));
const K = [16,17,18].map(physical.lattice);
const knownWords = () => physical.unbits(read(path.join(inputs('known'),'marked-334.bin')),560);
function run(file,args) {
  const r = cp.spawnSync(process.execPath,[file,...args],{encoding:'utf8',maxBuffer:64*1024*1024});
  process.stdout.write(r.stdout||''); process.stderr.write(r.stderr||'');
  if (r.error) throw r.error;
  assert.equal(r.status,0,'child failed '+file);
}
function writeJSON(file,value) {
  fs.writeFileSync(file,JSON.stringify(value)+'\n');
}
function nameFor(kind,shard) {
  return kind+'-'+String(shard).padStart(2,'0');
}
function range(kind,shard) {
  assert.ok(Object.hasOwn(counts,kind));
  assert.ok(Number.isInteger(shard)&&shard>=0&&shard<8);
  return [Math.floor(counts[kind]*shard/8),Math.floor(counts[kind]*(shard+1)/8)];
}
function screen(w) {
  const result=envelope.coloured(K[0],w);
  if (!result.flag) return {counts:result.counts,flag:null};
  const lifted=terminal.lift334(K[0],w);
  const final=terminal.terminal(...K,w,lifted.links);
  return {counts:result.counts,flag:result.flag,first:{nodes:lifted.nodes,feasible:lifted.leaves,saturated:lifted.links.length},final};
}
function leaf(kind,shard) {
  fs.mkdirSync(output,{recursive:true});
  const [start,stop]=range(kind,shard),label=nameFor(kind,shard);
  const data=path.join(output,label+'.json.gz');
  if(kind==='low') {
    run(path.join(inputs('low'),'verify.cjs'),['--part',String(start),String(stop),data]);
  } else if(kind==='known') {
    const words=knownWords(),rows=[];
    for(let i=start;i<stop;i++)rows.push([i,screen(words[i])]);
    fs.writeFileSync(data,zlib.gzipSync(JSON.stringify(rows)));
  } else {
    const words=common.parseBitsText(read(path.join(inputs('common'),'ordinary274.txt')).toString(),455);
    const flags=json(path.join(inputs('common'),'marked-inputs.json')),rows=[];
    for(let i=start;i<stop;i++){
      const [id,a,b]=flags[i],r=common.pairs274(words[id],a,b);
      rows.push({i,st:r.st,ops:r.ops,raw:r.words.length?Buffer.from(common.pack(r.words)).toString('base64'):''});
    }
    fs.writeFileSync(data,zlib.gzipSync(JSON.stringify(rows)));
  }
  const bytes=read(data),receipt={head,run:process.env.GITHUB_RUN_ID,attempt:process.env.GITHUB_RUN_ATTEMPT,command:[process.execPath,...process.argv.slice(1)],node:process.version,kind,shard,start,stop,data:path.basename(data),bytes:bytes.length,sha256:sha(bytes),exit:0};
  writeJSON(path.join(output,label+'.receipt.json'),receipt);
  console.log(JSON.stringify(receipt));
}
function checkFlags() {
  const words=common.parseBitsText(read(path.join(inputs('common'),'ordinary274.txt')).toString(),455),k=physical.lattice(15),registry=physical.registry(k),flags=[],V=Array.from({length:15},(_,i)=>i);
  let labelled=0;
  for(let id=0;id<words.length;id++){
    const w=words[id],d=new Uint8Array(15),mu=V.map(()=>new Uint8Array(15));
    for(let t=0;t<w.length;t++)if(w[t]){const[a,b,c]=k.points[t];d[a]++;d[b]++;d[c]++;mu[a][b]++;mu[a][c]++;mu[b][c]++;}
    for(let a=0;a<15;a++)for(let b=a+1;b<15;b++){
      assert.ok(mu[a][b]<=10);
      if(mu[a][b]!==10)continue;
      labelled++;const rest=V.filter(i=>i!==a&&i!==b),isCommon=i=>w[k.index[(1<<a)|(1<<b)|(1<<i)]],order=[a,b,...rest.filter(isCommon),...rest.filter(i=>!isCommon(i))];
      const named=Uint8Array.from(k.points,([i,j,h])=>w[k.index[(1<<order[i])|(1<<order[j])|(1<<order[h])]]);
      if(registry.insert(named)[0])flags.push([id,a,b,d[a],d[b],284-d[a]-d[b]]);
    }
  }
  assert.equal(labelled,282);assert.equal(flags.length,153);
  assert.deepEqual(flags,json(path.join(inputs('common'),'marked-inputs.json')));
}
function merge() {
  fs.mkdirSync(output,{recursive:true});
  const collected=path.join(output,'low-shards');
  fs.mkdirSync(collected,{recursive:true});
  const medium=[],large=[],receipts=[];
  for(const kind of Object.keys(counts))for(let shard=0;shard<8;shard++){
    const [start,stop]=range(kind,shard),label=nameFor(kind,shard),receipt=json(path.join(leaves,label+'.receipt.json')),bytes=read(path.join(leaves,label+'.json.gz'));
    assert.equal(receipt.head,head); assert.equal(receipt.exit,0); assert.equal(receipt.kind,kind);assert.equal(receipt.shard,shard);assert.equal(receipt.start,start);assert.equal(receipt.stop,stop);assert.equal(receipt.bytes,bytes.length);assert.equal(receipt.sha256,sha(bytes));receipts.push(receipt);
    const rows=JSON.parse(zlib.gunzipSync(bytes));
    if(kind==='low'){
      assert.equal(rows.first,start);assert.equal(rows.stop,stop);
      fs.writeFileSync(path.join(collected,'part-'+start+'.json.gz'),bytes);
    } else {
      assert.equal(rows.length,stop-start);
      rows.forEach((r,i)=>assert.equal(kind==='common'?r.i:r[0],start+i));
      (kind==='common'?medium:large).push(...rows);
    }
  }
  run(path.join(inputs('low'),'verify.cjs'),['--collect',collected]);
  checkFlags();
  const words=knownWords(),universe=physical.registry(K[0]);
  for(let i=0;i<words.length;i++)assert.deepEqual(universe.insert(words[i]),[true,i]);
  assert.equal(large.length,words.length);
  const knownWitnesses=large.filter(x=>x[1].final?.witness);
  const oldMarked=physical.unbits(read(path.join(inputs('basis'),'root274.bin')),560);
  assert.equal(oldMarked.length,598);
  const selected=new Map(),origin=[],newOut=[];
  function use(w,source){
    const [added,id]=universe.insert(w);
    if(!selected.has(id)){selected.set(id,source);origin.push([id,source]);}
    if(added)newOut.push([id,screen(w)]);
  }
  oldMarked.forEach((w,i)=>use(w,['removed-root',i]));
  let labelled=0;
  for(const row of medium){
    const w=physical.unbits(Buffer.from(row.raw,'base64'),560);
    assert.equal(w.length,row.ops.length);labelled+=row.st.leaves;
    w.forEach((v,i)=>use(v,['common',row.i,i]));
  }
  const ids=[...selected.keys()],classes=ids.map(i=>universe.words[i]);
  const physicalBytes=Buffer.from(physical.pack(classes));
  fs.writeFileSync(path.join(output,'maximum274-marked-classes.bin'),physicalBytes);
  writeJSON(path.join(output,'maximum274-identities.json'),origin);
  writeJSON(path.join(output,'new-class-screens.json'),newOut);
  const relevantWitnesses=ids.filter(i=>i<large.length?!!large[i][1].final?.witness:!!newOut.find(a=>a[0]===i)?.[1]?.final?.witness);
  const summary={head,run:process.env.GITHUB_RUN_ID,node:process.version,checkedLeafHashes:receipts.map(r=>[r.kind,r.shard,r.sha256]),lowParents:10828,knownClasses:words.length,knownDirect:large.filter(x=>x[1].flag).length,knownWitnesses:knownWitnesses.map(v=>v[0]),commonFlagClasses:medium.length,commonLabelled:labelled,maximum274Classes:ids.length,newClasses:newOut.length,maximum274Witnesses:relevantWitnesses,physicalSha256:sha(physicalBytes),exit:0};
  writeJSON(path.join(output,'summary.json'),summary);
  fs.rmSync(collected,{recursive:true});
  console.log(JSON.stringify(summary));
}
if(process.argv[2]==='leaf')leaf(process.argv[3],Number(process.argv[4]));
else if(process.argv[2]==='merge')merge();
else throw Error('expected leaf or merge');
