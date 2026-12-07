'use strict';
function assert(ok, why) { if (!ok) throw Error(why); }
function wordEnergy(word) {
  assert(Array.isArray(word) && word.length % 2 === 0,'word shape');
  const from = [], to = [];
  let E = 0;
  for (let j=0; j<word.length; j+=2) {
    const a=word[j], b=word[j+1];
    assert(Number.isSafeInteger(a) && 0<a && a<49 && Number.isSafeInteger(b) && 0<b && b<49 && a!==b && (j===0 || word[j-2]<a),'sparse permutation');
    from.push(a); to.push(b); E+=(a-b)*(a-b);
  }
  assert(to.sort((a,b)=>a-b).every((b,j)=>b===from[j]),'permutation bijection');
  return E;
}
function receipt(r, length) {
  const n=length, indices=new Set();
  assert(r.n===49 && r.L===44 && r.original===n && r.verified===n && r.remaining.length===0,'original receipt');
  if(n===0) return {one:0,two:0,min:null};
  let groups=0, one=0, two=0, min=null;
  function bound(row) {
    assert(Array.isArray(row)&&row.length===5 && typeof row[4]==='boolean','inequality row shape');
    if(row[4]) {
      assert(Number.isSafeInteger(row[2]) && 100000n*BigInt(row[2])>1193333115437n,'strict original lower bound');
      min=min===null?row[2]:Math.min(min,row[2]);
    }
  }
  for (const [row,count] of r.stage1) {
    assert(Number.isSafeInteger(count) && count>0,'first-stage multiplicity');
    groups+=count; bound(row); if(row[4]) one+=count;
  }
  for (const {row,words} of r.stage2) {
    bound(row); assert(row[4] && words.length>0,'second stage left open');
    for(const j of words) {
      assert(Number.isSafeInteger(j)&&j>=0&&j<n&&!indices.has(j),'second-stage index'); indices.add(j);
    }
    two+=words.length;
  }
  assert(groups===n && one+two===n && one===r.stage1Passed && two===r.stage2Passed && min!==null,'stage coverage');
  return {one,two,min};
}
async function audit(files,read) {
  const records=[];
  for(let cell=0;cell<20;++cell) {
    const prefix=cell+'/';
    const names=Object.keys(files).filter(x=>x.startsWith(prefix)).map(x=>x.slice(prefix.length));
    const split=names.includes('inventory.json'), invName=prefix+(split?'inventory.json':'0-words.json');
    const inv=JSON.parse(await read(invName)), count=split?inv.knownWords:inv.words.length;
    assert(inv.n===49 && inv.L===44 && inv.cell===cell && (split?inv.full:inv.exhausted) && inv.graph.count===count,'exhaustion '+cell);
    const graphVisits=inv.graph.stats.reduce((s,t)=>s+t.visits,0);
    const seen=new Set(), chunks=[]; let one=0,two=0,min=null;
    const offsets=split?Array.from({length:Math.ceil(count/1000)},(_,i)=>1000*i):[0];
    for(const off of offsets) {
      const w=split?prefix+'words-'+off+'.json':invName, k=prefix+(split?'checked-'+off+'.json':'0-receipt.json');
      const [ww,rr]=await Promise.all([split?read(w).then(JSON.parse):inv.words,read(k).then(JSON.parse)]);
      assert(ww.length===Math.min(1000,count-off),'chunk cardinality');
      for(const word of ww) {
        assert(wordEnergy(word)===44,'word energy '+cell);
        const id=word.join(','); assert(!seen.has(id),'duplicate graph word within one interval'); seen.add(id);
      }
      const s=receipt(rr,ww.length); one+=s.one; two+=s.two;
      if(s.min!==null) min=min===null?s.min:Math.min(min,s.min);
      chunks.push({offset:off,count:ww.length,words:files[w],receipt:files[k]});
    }
    assert(seen.size===count && one+two===count,'inventory coverage');
    records.push({cell,graphVisits,wordOccurrences:count,stage1Passed:one,stage2Passed:two,minLowerTimes1e7:min,inventory:files[invName],chunks});
  }
  const sum=k=>records.reduce((s,v)=>s+v[k],0), n=sum('wordOccurrences');
  assert(n===209711 && sum('graphVisits')===2319089,'unrestricted original graph totals for the 20 restricted cells');
  return {n:49,L:44,intervals:20,graphVisits:sum('graphVisits'),wordOccurrences:n,stage1Passed:sum('stage1Passed'),stage2Passed:sum('stage2Passed'),remaining:0,minLowerTimes1e7:Math.min(...records.map(x=>x.minLowerTimes1e7??Infinity)),originalRootOfficialChecked:false,cells:records};
}
module.exports={audit};
if(require.main===module){
  const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');
  const root=path.join(__dirname,'cells'), ids={};
  for(let i=0;i<20;++i) for(const name of fs.readdirSync(path.join(root,String(i)))) {
    const key=i+'/'+name, bytes=fs.readFileSync(path.join(root,key));
    ids[key]=crypto.createHash('sha1').update('blob '+bytes.length+'\0').update(bytes).digest('hex');
  }
  const read=async k=>fs.readFileSync(path.join(root,k),'utf8');
  audit(ids,read).then(r=>console.log(JSON.stringify(r,null,2))).catch(e=>{console.error(e);process.exitCode=1;});
}
