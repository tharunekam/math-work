'use strict';
function render(id,kind,offset,items,bad,pool){
  const l=(items,fmt)=>'['+items.map(fmt).join(',')+']',poly=p=>l(p,String),at=i=>poly(pool[i]);
  const tag=kind==='reduction'?'R':'B',scope='Erdos132.ConicReduction.F'+String(id).padStart(4,'0')+tag+String(offset).padStart(4,'0');
  const start=['import ConicPolynomialReduction','','set_option maxRecDepth 100000','set_option maxHeartbeats 0','namespace '+scope,'open Erdos132.ConicReduction',''];
  if(kind==='reduction'){
    const rem=f=>'⟨'+at(f[0])+','+f[1]+','+at(f[2])+'⟩',ret=f=>'⟨'+at(f[0])+','+at(f[1])+'⟩';
    const row=r=>'⟨'+at(r.raw)+','+r.scale+','+l(r.removals,rem)+','+l(r.radical,ret)+','+at(r.out)+'⟩';
    start.push('def blockers : List (List Int) := '+l(bad,at),'','def records : List Reduction :=','  '+l(items,row),'',
      'theorem checked : records.all (valid blockers)=true := by decide');
  }else{
    const row=b=>'⟨'+[at(b.a),at(b.b),at(b.out),String(b.scale),at(b.u),at(b.v)].join(',')+'⟩';
    start.push('def records : List Bezout :=','  '+l(items,row),'','theorem checked : records.all validBezout=true := by decide');
  }
  start.push('','end '+scope,'#print axioms '+scope+'.checked','');return start.join('\n');
}
module.exports=render;
if(require.main===module){
  const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto'),read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8')),
    {generate}=require('./certify-conic-spoke-elimination.js'),replay=require('./replay-conic-spoke-factor-proofs.js');
  const [shardDir,output,stride]=process.argv.slice(2),shard=Number(shardDir),nshards=Number(stride||16);
  if(!Number.isInteger(shard)||!Number.isInteger(nshards)||nshards<1||shard<0||shard>=nshards)throw Error('shard');
  fs.mkdirSync(output,{recursive:true});const families=read('seven-five-family-conics.json'),charts=read('seven-five-conic-stars.json'),census=read('conic-spoke-bezout-census.json'),prior=read('conic-spoke-factor-proof-receipt.json'),manifest=[];
  let serial=0;
  for(const f of families){
    const pkt=generate(f,charts.find(c=>c.idx===f.idx)),entry=prior.families.find(z=>z.idx===f.idx),counts=census.find(z=>z.idx===f.idx);
    if(JSON.stringify(replay(pkt))!==JSON.stringify(entry)||pkt.simplifications.length!==counts.simplifications||pkt.bezouts.length!==counts.bezouts)throw Error('exact certificate census mismatch');
    for(const [kind,full] of [['reduction',pkt.simplifications],['bezout',pkt.bezouts]]){
      for(let lo=0;lo<full.length;lo+=48){
        const my=serial++%nshards;if(my!==shard)continue;
        const records=full.slice(lo,lo+48),source=render(f.idx,kind,lo,records,pkt.badIds,pkt.pool),
          stem='ConicFactors'+String(f.idx).padStart(4,'0')+(kind==='reduction'?'R':'B')+String(lo).padStart(4,'0');
        fs.writeFileSync(path.join(output,stem+'.lean'),source);
        manifest.push({module:stem,family:f.idx,kind,offset:lo,count:records.length,sha256:crypto.createHash('sha256').update(source).digest('hex')});
      }
    }
  }
  fs.writeFileSync(path.join(output,'trace-manifest.json'),JSON.stringify(manifest)+'\n');
  console.log(JSON.stringify({shard,nshards,modules:manifest.length,records:manifest.reduce((a,v)=>a+v.count,0)}));
}
