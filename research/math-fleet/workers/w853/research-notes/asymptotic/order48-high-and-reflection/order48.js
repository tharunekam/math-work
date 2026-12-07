'use strict';
function moduleOf(source) {
  const m={exports:{}};
  new Function('module','require',source)(m,{main:null});
  return m.exports;
}
function replaceTogether(source, values) {
  const entries=Object.entries(values);
  for(let i=0;i<entries.length;i++) source=source.split(entries[i][0]).join('@@48!'+i+'@');
  for(let i=0;i<entries.length;i++) source=source.split('@@48!'+i+'@').join(entries[i][1]);
  return source;
}
function open(raw) {
 const n=48,read=k=>{const s=raw['kernel/inputs/'+k];if(typeof s!=='string')throw Error('missing input '+k);return s;};
 const stock=moduleOf(read('order49.js')).open(read),eng=stock.eng;
 const setup=read('setup49.js').replaceAll('49,49','48,48').replaceAll('mul(35,','mul(36,');
 const make=replaceTogether(read('make-medium49.js'),{'31159':'31161','31155':'31159','25597':'25598','mul(154,prefixRaw)':'mul(157,prefixRaw)','mul(148,power(high,2))':'mul(151,power(high,2))','1410,1000':'1415,1000','mul(35,':'mul(36,'});
 const oddTemple="write('signed-odd-temple-51.js',load('signed-odd-temple-61.js').replace('q(426,1000)','q(430,1000)').replace('q(97,1000000)','q(155,1000000)'));";
 const prep=read('prepare-lower49.js').replace(/^write\('signed-odd-temple-51.js'.+$/m,oddTemple).replaceAll('1410,1000','1415,1000').replaceAll('mul(35,','mul(36,');
 const oddTest="mk('natural-trial-58.js','signed-odd-trial-61.js',s=>s.replaceAll('97n**2n','155n**2n').replaceAll('.000097','.000155').replaceAll('426n*W','430n*W').replaceAll('\".426\"','\".430\"'));";
 const calibration=replaceTogether(read('calibration49.js').replaceAll('49','48'),{'31155':'31159','31159':'31161','6541':'6542','.06541':'.06542','25597000':'25598000','6966000000000':'7114000000000','220000000000':'228000000000','281830000':'281630000','154000000000':'157000000000','148000000000':'151000000000','1410000':'1415000'}).replace(/^mk\('natural-trial-58.js'.+$/m,oddTest).replaceAll('>35*wf','>36*wf').replaceAll('specialUpper:35','specialUpper:36');
 const A={...stock.A,more:{...stock.A.more,'prepare-lower.js':prep,'strengthen-primitives.js':stock.A.more['strengthen-primitives.js'].replaceAll('mul(35,','mul(36,')},local:{...stock.A.local,'finite-energy-53/setup-domain.js':setup,'finite-energy-48/make-medium55-signed.js':make}};
 const top=JSON.parse(A.high['production-inputs.json']),runtime=moduleOf(A.high['v8-runtime.js']).runtime;
 function prerequisites(){
  const g=moduleOf(read('prior/gather50.js')).gather(A,setup),geometry=moduleOf(read('finite-shape49.js').replaceAll('49','48')).verify(JSON.parse(A.low['profile.json'])),q=runtime({sources:{...top.sources,...A.more,'calibration48.js':calibration},data:{...top.data,'inputs-58-60.json':g.inp}}).get('calibration48').verify();
  return {g,calibration:q,geometry};
 }
 function high(g){
  const staticSource=raw['kernel/static49.js'].replaceAll('49','48').replaceAll('1.19334','1.19339').replaceAll('mul(35,','mul(36,').replace('refl.initial!==1322||refl.finalThreshold>432||432000>180*48*48','refl.initial!==1268||refl.finalThreshold>414||414000>180*48*48');
  const std={...top.sources,...A.more,'small-58-60.js':g.small,'gram-even-resolvent-51.js':top.sources['gram-even-resolvent.js'].replace('mul(34,prefix)','mul(36,prefix)')},data={...top.data,'inputs-58-60.json':g.inp};
  const core={eng:{assemble:()=>({std,data,runtime})},A,d:{}};
  const born=[51,52,53,54,55,57,58,60,65,70,75,80,85,90,100,110,120,126],bands=born.slice(1).map((v,i)=>[v,born[i]]);
  return moduleOf(raw['kernel/strict-weighted.js']).verify(48,core,k=>k==='static48.js'?staticSource:raw['kernel/'+k],bands);
 }
 function inputs(){
   const d=eng.initial(48,A),K=eng.assemble(48,A,d),r=K.runtime({sources:K.std,data:K.data});
   const low={rows:[r.get('raw-variance-assignment').pricesForVariance(48,600,1700)],jointRows:[r.get('joint-capacity-second').pricesForVariance(48,600,1700)]};
   return {d,p:eng.prices(48,A),low};
 }
 function model(bundle){
  const {d,p,low}=bundle,AA={...A,lowGrid:low,centralRescue:true},core={n,d,p,A:AA,eng},local=moduleOf(read('prior/local-tools.js')),solver=moduleOf(read('prior/solver.js').replace('n===50?L>=44&&L<=80','n<=50?L>=40&&L<=84')),special=moduleOf(read('prior/row-cap-specialization.js')),scales=moduleOf(A.low['calibrate-scale.js']),geo=moduleOf(read('prior/physical-overlap.js')).create(n,scales),bounds=moduleOf(read('prior/sorted-row-bounds.js'));
  geo.rows=L=>bounds.exactRows(n,L,scales);
  return {core,original:L=>special.make(n,L,AA,d,p,eng,solver,local,geo),conditioned:L=>moduleOf(raw['conditioned-direct.js']).run(core,k=>k==='../../conditioned-sources.json'?raw['conditioned-sources.json']:read(k),L).one};
 }
 return {A,eng,read,prerequisites,high,inputs,model,n,top};
}
module.exports={open,moduleOf,replaceTogether};
