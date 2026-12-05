'use strict';
const fs=require('node:fs'),path=require('node:path'),cp=require('node:child_process'),crypto=require('node:crypto'),zlib=require('node:zlib'),assert=require('node:assert/strict');
const root=__dirname,m=JSON.parse(fs.readFileSync(path.join(root,'manifest.json'))),input=path.join(root,'checker','order6-10.json.gz'),roster=JSON.parse(zlib.gunzipSync(fs.readFileSync(input))),expected=new Map();
const entries=Object.entries(m.result_files).sort();
const gitHash=b=>crypto.createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex');
for(const [name,sha]of entries){const bytes=fs.readFileSync(path.join(root,'per-root',name));assert.equal(gitHash(bytes),sha);for(const line of bytes.toString('utf8').trim().split('\n')){const row=JSON.parse(line),k=row.e+'/'+row.id;assert(!expected.has(k));expected.set(k,row);}}
const ids=[52,53,54].flatMap(e=>roster['s9e'+e].map((_,id)=>[e,id]));
assert.equal(ids.length,1365);assert.equal(expected.size,ids.length);assert.equal(gitHash(fs.readFileSync(input)),m.original_roster_oid);
function run(args){return cp.execFileSync(process.execPath,args,{encoding:'utf8',maxBuffer:8*1024*1024});}
const [mode,a,b,d]=process.argv.slice(2);
if(mode==='shard'){
 const shard=Number(a),width=Number(b);assert(Number.isInteger(shard)&&shard>=0&&shard<width);
 const out=path.join(d,'shard-'+shard+'.jsonl');fs.mkdirSync(d,{recursive:true});const f=fs.openSync(out,'wx');let count=0;
 try{for(const [at,[e,id]]of ids.entries())if(at%width===shard){
   const line=run([path.join(root,'checker','sparse14.cjs'),'--input='+input,'--order=9','--edge='+e,'--start='+id,'--end='+(id+1),'--through=14','--hmin=4','--sym=true']);
   const {status,oid,rosterLength,inputWord,seconds,...data}=JSON.parse(line);assert.equal(status,'COMPLETE');assert.equal(oid,m.original_roster_oid);assert.equal(inputWord,roster['s9e'+e][id]);assert.equal(rosterLength,roster['s9e'+e].length);
   assert.deepEqual(data,expected.get(e+'/'+id));assert(Number.isFinite(seconds)&&seconds>=0);
   fs.writeSync(f,JSON.stringify({at,e,id,seconds,record_oid:gitHash(Buffer.from(JSON.stringify(data)+'\n'))})+'\n');count++;
 }}finally{fs.closeSync(f);}
 console.log(JSON.stringify({shard,width,count,source_oid:m.checker_source_oid}));
}else if(mode==='join'){
 const width=Number(a),dir=b,out=d;assert(Number.isInteger(width)&&width>0);
 const seen=new Set(),shards=[];for(let i=0;i<width;i++){
  const file=fs.readFileSync(path.join(dir,'shard-'+i+'.jsonl'));let count=0;
  for(const line of file.toString().trim().split('\n')){const x=JSON.parse(line),{at,e,id}=x;
   assert(Number.isInteger(at)&&at>=0&&at<ids.length&&at%width===i&&!seen.has(at));assert.deepEqual(ids[at],[e,id]);assert.equal(x.record_oid,gitHash(Buffer.from(JSON.stringify(expected.get(e+'/'+id))+'\n')));seen.add(at);count++;
  }shards.push({shard:i,count,sha256:crypto.createHash('sha256').update(file).digest('hex')});
 }
 assert.equal(seen.size,1365);
 const observed=JSON.parse(run([path.join(root,'verify.cjs'),root]));
 const joined={complete:true,total:seen.size,classes:observed.classes,levels:observed.levels,shards,head:process.env.GITHUB_SHA??null,run:process.env.GITHUB_RUN_ID??null,attempt:process.env.GITHUB_RUN_ATTEMPT??null,node:process.version,baseline_tree:process.env.W67_BASELINE_TREE??null};
 fs.writeFileSync(out,JSON.stringify(joined,null,2)+'\n');console.log(JSON.stringify(joined));
}else throw Error('use shard INDEX WIDTH OUTDIR, or join WIDTH SHARDDIR OUTPUT');
