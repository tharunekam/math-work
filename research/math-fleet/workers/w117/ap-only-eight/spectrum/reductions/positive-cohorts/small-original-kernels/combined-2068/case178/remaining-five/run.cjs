'use strict';
const fs = require('node:fs');
const zlib = require('node:zlib');
const path = require('node:path');
const crypto = require('node:crypto');
const {execFileSync} = require('node:child_process');
const {pipeline} = require('node:stream/promises');
const config = require('./cases.json');
const hash = (bytes, algorithm='sha256') => crypto.createHash(algorithm).update(bytes).digest('hex');
const gitHash = (bytes) => hash(Buffer.concat([Buffer.from('blob '+bytes.length+'\0'), bytes]), 'sha1');
function insist(condition, message) { if (!condition) throw new Error(message); }
function rawGit(ref, name) {
  return execFileSync('curl',['--fail','--silent','--show-error','--location','--retry','3',
    'https://raw.githubusercontent.com/tharunekam/math-work/'+ref+'/'+name],{maxBuffer:32*1024*1024});
}
function originalRows() {
  const rows=[];
  for(const [last,sign] of [[2,-1],[16,1]]) {
    for(let step=1;last*step<278;step++)
      for(let start=1;start+last*step<=278;start++)
        rows.push(Array.from({length:last+1},(_,j)=>sign*(start+j*step)));
  }
  for(let d=1;d<=139;d++) rows.push([-(279-2*d),-(279-d)]);
  rows.push([-278],[-277],Array.from({length:15},(_,j)=>262+j));
  const dimacs='p cnf 278 '+rows.length+'\n'+rows.map(row=>row.join(' ')+' 0\n').join('');
  insist(hash(dimacs)===config.original_sha256,'canonical original numeric row mismatch');
  return rows;
}
async function run() {
  const red=Number(process.argv[2]);
  const item=config.remaining.find(c=>c.red===red);
  insist(item,'unknown case option');
  for(const module of config.raw_pinned_modules){
    const bytes=rawGit(module.ref,module.path);
    insist(gitHash(bytes)===module.git,'source object '+module.name);
    fs.writeFileSync(path.join(__dirname,module.name),bytes);
  }
  const {bitplaneSearch}=require('./bitplane.cjs');
  const {auditOriginalTape}=require('./independent.cjs');
  const output='checked-'+red;
  fs.mkdirSync(output,{recursive:true});
  fs.copyFileSync(__filename,output+'/run.cjs');
  fs.copyFileSync(path.join(__dirname,'cases.json'),output+'/cases.json');
  const started=Date.now(), rows=originalRows(), steps=[];
  const rawFile=output+'/whole-or-prefix.u16';
  const stream=fs.openSync(rawFile,'w');
  let total=0;
  function append(raw, guard, pinned, prepared) {
    const sha=hash(raw);
    if(pinned) insist(sha===pinned,'existing proof prefix changed');
    const verified=auditOriginalTape(raw,guard,rows,0);
    if(prepared) insist((verified.frontier.length>0)===prepared.bounded&&!prepared.model,'native/kernel-validator disagreement');
    fs.writeFileSync(stream,raw);
    total+=verified.counts.nodes;
    steps.push({guard,sha256:sha,counts:verified.counts,remaining:verified.frontier.length});
    return verified.frontier.map(suffix=>guard.concat(suffix));
  }
  let raw,first;
  if(red===168) {
    const ref=config.absorbed_168,mb=rawGit(ref.ref,ref.path+'/frontier.json');
    insist(gitHash(mb)===ref.frontier_git,'old frontier identity');
    const old=JSON.parse(mb);
    const parts=old.parts.map(p=>{
      const b=rawGit(ref.ref,ref.path+'/'+p.name);
      insist(hash(b)===p.sha256&&gitHash(b)===p.git,'old raw part');
      return b;
    });
    const compressed=Buffer.concat(parts);
    insist(hash(compressed)===old.gzip_sha256,'old compressed source identity');
    raw=zlib.gunzipSync(compressed);
  } else {
    first=bitplaneSearch(item.guard,rows,item.initial_words);
    raw=first.raw;
  }
  let queue=append(raw,item.guard,item.required_prefix_sha256,first).reverse();
  const from=total;
  while(queue.length && total<120000000 && Date.now()-started<75*60000) {
    const g=queue.pop(), made=bitplaneSearch(g,rows,450000);
    insist(!made.model,'source produced an actual extension instead of a refutation');
    const pending=append(made.raw,g,null,made);
    for(let i=pending.length-1;i>=0;i--) queue.push(pending[i]);
  }
  fs.closeSync(stream);
  const all=fs.readFileSync(rawFile);
  const final=auditOriginalTape(all,item.guard,rows,0);
  const frontier=final.frontier.map(s=>item.guard.concat(s));
  insist(final.counts.nodes===total&&JSON.stringify(frontier)===JSON.stringify(queue.slice().reverse()),'whole source audit');
  const receipt={red,scope:item.scope,guard:item.guard,ordered_guard:item.exact_ordered_guard,first_words:from,
    whole_ordinal_sha256:hash(all),whole_ordinal_words:total,counts:final.counts,source_sha256:config.original_sha256,
    original_option_complete:!frontier.length,frontier,steps,whole_historical_178:false,whole_H4:false};
  fs.writeFileSync(output+'/verified.json',JSON.stringify(receipt,null,2)+'\n');
  await pipeline(fs.createReadStream(rawFile),zlib.createGzip({level:2}),fs.createWriteStream(rawFile+'.gz'));
  fs.unlinkSync(rawFile);
  console.log('SOURCE_CHECKED',red,total,receipt.whole_ordinal_sha256,'remaining',frontier.length);
}
run().catch(e=>{console.error(e);process.exitCode=1});
