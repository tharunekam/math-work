'use strict';
function emit(specs,render){
  const list=(v,f=String)=>'['+v.map(f).join(',')+']',tr=v=>'⟨'+v.join(',')+'⟩',
    pack=w=>[...w].reduce((n,c,j)=>n+(BigInt(c)<<BigInt(j*3)),0n).toString();
  const pure=['import PhysicalConicParameterCore','','set_option maxRecDepth 100000','set_option maxHeartbeats 0',
    'namespace Erdos132.ConicGram.Cases','open Erdos132.PositiveGramPacket','open Erdos132.ConicGram',''];
  const real=['import PhysicalConicPackets','import OriginalSevenConicParameter','','namespace Erdos132.ConicGram.Cases','open Erdos132.ConicGram',''];
  const pp=[],rr=[];
  for(const {target:f,packet:t} of specs){
    const id=String(f.idx).padStart(4,'0'),name='f'+id,w='w'+id,hues=f.huePermutation;
    pure.push(render(t,f.idx), 'def '+name+' : Family :=',
       '  ⟨'+pack(f.sourceWord)+','+list(f.sitePermutation)+','+list(hues)+','+hues.indexOf(f.free[0])+','+
       hues.indexOf(f.free[1])+','+f.H+','+list(hues,h=>tr(f.palette[h]))+','+tr(f.quad)+',('+f.base[0]+','+f.base[1]+')⟩','',
       'theorem '+name+'_equations : checked '+name+' '+w+'=true := by decide',
       'theorem '+name+'_relabeled : reindexed '+name+' '+w+' := by decide',
       'theorem '+name+'_proper : properParam '+name+'=true := by decide','');
    pp.push(...[w+'_valid',name+'_equations',name+'_relabeled',name+'_proper']);
    real.push('theorem '+name+'_all_realizations : PhysicalParameter '+name+' :=',
      '  physicalParameter_of_certificates '+name+' '+w+' '+w+'_valid '+name+'_equations '+name+'_relabeled '+name+'_proper','');
    rr.push(name+'_all_realizations');
  }
  pure.push('end Erdos132.ConicGram.Cases',...pp.map(k=>'#print axioms Erdos132.ConicGram.Cases.'+k),'');
  real.push('end Erdos132.ConicGram.Cases',...rr.map(k=>'#print axioms Erdos132.ConicGram.Cases.'+k),'');
  return [pure.join('\n'),real.join('\n')];
}
module.exports=emit;
if(require.main===module){
 const fs=require('node:fs'),path=require('node:path'),read=n=>fs.readFileSync(path.join(__dirname,n),'utf8'),json=n=>JSON.parse(read(n));
 const gram=require('./seven-rigid-gram-eliminants.js'),build=require('./make-seven-positive-gram-trace.js'),
    specs=require('./seven-conic-gram-targets.js'),{renderTrace,replayTrace}=require('./render-positive-gram-packets.js');
 const rows=json('seven-five-family-conics.json').map(F=>{const target=specs(F),packet=build(target.word,7,gram,5,target.terms.map(t=>t.poly));replayTrace(packet);return {target,packet};});
 if(JSON.stringify(rows)!==JSON.stringify(json('seven-conic-gram-certificates.json')))throw Error('signed conic family certificate differs');
 const [p,r]=emit(rows,renderTrace);if(p!==read('PhysicalConicPackets.lean')||r!==read('PhysicalConicCases.lean'))throw Error('generated conic source changed');
 console.log(JSON.stringify({families:rows.length,exactConsequences:rows.reduce((n,r)=>n+r.target.terms.length,0),
   rawMinors:rows.reduce((n,r)=>n+r.packet.minors.length,0),sparseRows:rows.reduce((n,r)=>n+r.packet.rows.length,0)}));
}
