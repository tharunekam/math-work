'use strict';
function moduleOf(source) {
  const m={exports:{}};
  new Function('module','require',source)(m,{main:null});
  return m.exports;
}
function replaceTogether(source, values) {
  const entries=Object.entries(values);
  for(let i=0;i<entries.length;i++) source=source.split(entries[i][0]).join('@@47!'+i+'@');
  for(let i=0;i<entries.length;i++) source=source.split('@@47!'+i+'@').join(entries[i][1]);
  return source;
}
function open(raw) {
 const n=47,read=k=>{const s=raw['kernel/inputs/'+k];if(typeof s!=='string')throw Error('missing input '+k);return s;};
 function endpoint(s){return s.replaceAll('1105,1000','1106,1000').replaceAll('1.105','1.106');}
 const stock=moduleOf(read('order49.js')).open(read),eng=stock.eng;
 const setup=endpoint(read('setup49.js')).replaceAll('49,49','47,47').replaceAll('mul(35,','mul(38,');
 const make=endpoint(replaceTogether(read('make-medium49.js'),{'31159':'31164','31155':'31162','25597':'25600','mul(154,prefixRaw)':'mul(160,prefixRaw)','mul(148,power(high,2))':'mul(153,power(high,2))','1410,1000':'1415,1000','mul(35,':'mul(38,'}));
 const oddTemple="write('signed-odd-temple-51.js',load('signed-odd-temple-61.js').replace('q(178,1000)','q(177974,1000000)').replace('q(426,1000)','q(430,1000)').replace('q(97,1000000)','q(162,1000000)'));";
 const prep=read('prepare-lower49.js').replace(/^write\('signed-odd-temple-51.js'.+$/m,oddTemple).replaceAll('1410,1000','1415,1000').replaceAll('mul(35,','mul(38,');
 const oddTest="mk('natural-trial-58.js','signed-odd-trial-61.js',s=>s.replaceAll('178000','177974').replaceAll('.178000','.177974').replaceAll('97n**2n','162n**2n').replaceAll('.000097','.000162').replaceAll('426n*W','430n*W').replaceAll('\".426\"','\".430\"'));";
 const calibration=endpoint(replaceTogether(read('calibration49.js').replaceAll('49','47'),{'31155':'31162','31159':'31164','6541':'6543','.06541':'.06543','1193400000000':'1193450000000','25597000':'25600000','6966000000000':'7268000000000','220000000000':'237000000000','281830000':'281800000','154000000000':'160000000000','148000000000':'153000000000','1410000':'1415000'}).replace(/^mk\('natural-trial-58.js'.+$/m,oddTest).replaceAll('>35*wf','>38*wf').replaceAll('specialUpper:35','specialUpper:38'));
 const A={...stock.A,more:{...stock.A.more,'prepare-lower.js':prep,'strengthen-primitives.js':stock.A.more['strengthen-primitives.js'].replaceAll('mul(35,','mul(38,')},local:{...stock.A.local,'finite-energy-53/setup-domain.js':setup,'finite-energy-47/make-medium55-signed.js':make}};
 // Calibration certifies the natural fourth scale moment below 16.431 at this order.
 function fourth(s){return s.replaceAll('q(1643,100)','q(16431,1000)').replaceAll('q("16.43")','q("16.431")');}
 function updateSources(src){const z=JSON.parse(src);for(const k of Object.keys(z.sources))z.sources[k]=fourth(z.sources[k]);return JSON.stringify(z);}
 A.high={...A.high,'production-inputs.json':updateSources(A.high['production-inputs.json'])};
 A.low={...A.low,'source-and-inputs.json':updateSources(A.low['source-and-inputs.json'])};
 for(const k of Object.keys(A.more))A.more[k]=fourth(A.more[k]);
 const top=JSON.parse(A.high['production-inputs.json']),runtime=moduleOf(A.high['v8-runtime.js']).runtime;
 function prerequisites(){
  const g=moduleOf(read('prior/gather50.js')).gather(A,setup),geometry=moduleOf(read('finite-shape49.js').replaceAll('49','47')).verify(JSON.parse(A.low['profile.json'])),q=runtime({sources:{...top.sources,...A.more,'calibration47.js':calibration},data:{...top.data,'inputs-58-60.json':g.inp}}).get('calibration47').verify();
  return {g,calibration:q,geometry};
 }
 function high(g){
  const staticSource=endpoint(raw['kernel/static49.js']).replaceAll('49','47').replaceAll('1.19334','1.19345').replaceAll('mul(35,','mul(38,').replace('refl.initial!==1322||refl.finalThreshold>432||432000>180*47*47','refl.initial!==1216||refl.finalThreshold>398||396000>180*47*47');
  const std={...top.sources,...A.more,'small-58-60.js':g.small,'gram-even-resolvent-51.js':top.sources['gram-even-resolvent.js'].replace('mul(34,prefix)','mul(38,prefix)')},data={...top.data,'inputs-58-60.json':g.inp};
  const core={eng:{assemble:()=>({std,data,runtime})},A,d:{}};
  const born=[57,58,60,65,70,75,80,85,90,100,110,120,126],bands=born.slice(1).map((v,i)=>[v,born[i]]);
  return moduleOf(raw['kernel/strict-weighted.js']).verify(47,core,k=>k==='static47.js'?staticSource:raw['kernel/'+k],bands);
 }
 function inputs(){
   const d=eng.initial(47,A),K=eng.assemble(47,A,d),r=K.runtime({sources:K.std,data:K.data});
   const low={rows:[r.get('raw-variance-assignment').pricesForVariance(47,600,1700)],jointRows:[r.get('joint-capacity-second').pricesForVariance(47,600,1700)]};
   return {d,p:eng.prices(47,A),low};
 }
 function model(bundle){
  const {d,p,low}=bundle,AA={...A,lowGrid:low,centralRescue:true},core={n,d,p,A:AA,eng},local=moduleOf(read('prior/local-tools.js')),solver=moduleOf(read('prior/solver.js').replace('n===50?L>=44&&L<=80','n<=50?L>=40&&L<=84')),special=moduleOf(read('prior/row-cap-specialization.js')),scales=moduleOf(A.low['calibrate-scale.js']),geo=moduleOf(read('prior/physical-overlap.js')).create(n,scales),bounds=moduleOf(read('prior/sorted-row-bounds.js'));
  geo.rows=L=>bounds.exactRows(n,L,scales);
  return {core,original:L=>special.make(n,L,AA,d,p,eng,solver,local,geo),conditioned:L=>moduleOf(raw['conditioned-direct.js']).run(core,k=>k==='../../conditioned-sources.json'?raw['conditioned-sources.json']:read(k),L).one};
 }
 return {A,eng,read,prerequisites,high,inputs,model,n,top};
}
module.exports={open,moduleOf,replaceTogether};
