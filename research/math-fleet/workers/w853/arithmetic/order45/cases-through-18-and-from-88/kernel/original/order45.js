'use strict';
function moduleOf(source) {
  const m={exports:{}};
  new Function('module','require',source)(m,{main:null});
  return m.exports;
}
function replaceTogether(source, values) {
  const entries=Object.entries(values);
  for(let i=0;i<entries.length;i++) source=source.split(entries[i][0]).join('@@45!'+i+'@');
  for(let i=0;i<entries.length;i++) source=source.split('@@45!'+i+'@').join(entries[i][1]);
  return source;
}
function open(raw){
function widen(s){return s.replaceAll('52,56,60,70]','52,56,60,70,72,74,76,78,80]').replaceAll('Array.from({length:71},(_,j)=>j)','Array.from({length:81},(_,j)=>j)').replaceAll('Array.from({length:281},(_,i)=>i/4)','Array.from({length:321},(_,i)=>i/4)');}
 const n=45,read=k=>{const s=raw['kernel/inputs/'+k];if(typeof s!=='string')throw Error('missing input '+k);return k==='prior/solver.js'?widen(s):s;};
 const stock=moduleOf(read('order49.js')).open(read),eng=stock.eng;
 const endpoint=s=>s.replaceAll('1105,1000','1107,1000').replaceAll('1.105','1.107');
 const setup=endpoint(read('setup49.js')).replaceAll('49,49','45,45').replaceAll('mul(35,','mul(37,');
 const make=endpoint(replaceTogether(read('make-medium49.js'),{'31159':'31171','31155':'31169','6539':'6542','25597':'25602','mul(154,prefixRaw)':'mul(167,prefixRaw)','mul(148,power(high,2))':'mul(159,power(high,2))','1410,1000':'1416,1000','mul(35,':'mul(37,'}));
 const oddTemple="write('signed-odd-temple-51.js',load('signed-odd-temple-61.js').replace('q(178,1000)','q(17819,100000)').replace('q(1785,10000)','q(17820,100000)').replaceAll('q(88950,1000000)','q(89160,1000000)').replaceAll('q(89260,1000000)','q(89180,1000000)').replace('q(426,1000)','q(431,1000)').replace('q(97,1000000)','q(176,1000000)'));";
 const prep=read('prepare-lower49.js').replace(/^write\('signed-odd-temple-51.js'.+$/m,oddTemple).replaceAll('1410,1000','1416,1000').replaceAll('mul(35,','mul(37,');
 const oddTest="mk('natural-trial-58.js','signed-odd-trial-61.js',s=>s.replaceAll('178500','178200').replaceAll('.178500','.178200').replaceAll('178000','178190').replaceAll('.178000','.178190').replaceAll('88950','89160').replaceAll('89260','89180').replaceAll('97n**2n','176n**2n').replaceAll('.000097','.000176').replaceAll('426n*W','431n*W').replaceAll('\".426\"','\".431\"'));";
 const cal=read('calibration49.js').replaceAll('49','45').replace(/^mk\('natural-trial-58.js'.+$/m,oddTest);
 const calibration=endpoint(replaceTogether(cal,{'31155':'31169','31159':'31171','6541':'6545','6539':'6542','.06541':'.06545','.06539':'.06542','1193400000000':'1193570000000','25597000':'25602000','6966000000000':'7598000000000','220000000000':'255000000000','281830000':'281560000','154000000000':'167000000000','148000000000':'159000000000','1410000':'1416000'})).replaceAll('>35*wf','>37*wf').replaceAll('specialUpper:35','specialUpper:37');
 const A={...stock.A,more:{...stock.A.more,'prepare-lower.js':prep,'strengthen-primitives.js':stock.A.more['strengthen-primitives.js'].replaceAll('mul(35,','mul(37,')},local:{...stock.A.local,'finite-energy-53/setup-domain.js':setup,'finite-energy-45/make-medium55-signed.js':make}};
 const fourth=s=>s.replaceAll('q(1643,100)','q(16432,1000)').replaceAll('q("16.43")','q("16.432")');function updated(s){const v=JSON.parse(s);for(const k of Object.keys(v.sources)){let x=widen(fourth(v.sources[k]));if(k==='local-primitive-54.js'||k==='dense-local-primitive54.js')x=x.replaceAll('q(25593,1000)','q(25602,1000)');v.sources[k]=x;}return JSON.stringify(v);}A.high={...A.high,'production-inputs.json':updated(A.high['production-inputs.json'])};A.low={...A.low,'source-and-inputs.json':updated(A.low['source-and-inputs.json'])};for(const k of Object.keys(A.more))A.more[k]=widen(fourth(A.more[k]));
 const top=JSON.parse(A.high['production-inputs.json']),runtime=moduleOf(A.high['v8-runtime.js']).runtime;
 function prerequisites(){const g=moduleOf(read('prior/gather50.js')).gather(A,setup),shape=moduleOf(read('finite-shape49.js').replaceAll('49','45')),geometry=shape.verify(JSON.parse(A.low['profile.json'])),q=runtime({sources:{...top.sources,...A.more,'calibration45.js':calibration},data:{...top.data,'inputs-58-60.json':g.inp}}).get('calibration45').verify();return {g,calibration:q,geometry};}
 function high(g,start=65){const staticSource=endpoint(raw['kernel/static49.js'].replace('53,54,55,57,58,60','53,54,55,56,57,58,59,60,61,62,63,64')).replaceAll('49','45').replaceAll('1.19334','1.19357').replaceAll('mul(35,','mul(37,').replace('refl.initial!==1322||refl.finalThreshold>432||432000>180*45*45','refl.initial!==1114||refl.finalThreshold>366||364000>180*45*45');
 const std={...top.sources,...A.more,'small-58-60.js':g.small,'gram-even-resolvent-51.js':top.sources['gram-even-resolvent.js'].replace('mul(34,prefix)','mul(37,prefix)')},data={...top.data,'inputs-58-60.json':g.inp},core={eng:{assemble:()=>({std,data,runtime})},A,d:{}},born=[start,...[55,56,57,58,59,60,61,62,63,64,65,70,75,80,85,90,100,110,120,126].filter(v=>v>start)],bands=born.slice(1).map((v,i)=>[v,born[i]]);return moduleOf(raw['kernel/strict-weighted.js']).verify(45,core,k=>k==='static45.js'?staticSource:raw['kernel/'+k],bands);}
 function inputs(){
   const d=eng.initial(45,A),K=eng.assemble(45,A,d),r=K.runtime({sources:K.std,data:K.data});
   const low={rows:[r.get('raw-variance-assignment').pricesForVariance(45,600,1700)],jointRows:[r.get('joint-capacity-second').pricesForVariance(45,600,1700)]};
   return {d,p:eng.prices(45,A),low};
 }
 function model(bundle){
  const {d,p,low}=bundle,AA={...A,lowGrid:low,centralRescue:true},core={n,d,p,A:AA,eng},local=moduleOf(read('prior/local-tools.js')),solver=moduleOf(read('prior/solver.js').replace('n===50?L>=44&&L<=80','n<=50?L>=40&&L<=84')),special=moduleOf(read('prior/row-cap-specialization.js')),scales=moduleOf(A.low['calibrate-scale.js']),geo=moduleOf(read('prior/physical-overlap.js')).create(n,scales),bounds=moduleOf(read('prior/sorted-row-bounds.js'));
  geo.rows=L=>bounds.exactRows(n,L,scales);
  return {core,original:L=>special.make(n,L,AA,d,p,eng,solver,local,geo),conditioned:L=>moduleOf(raw['conditioned-direct.js']).run(core,k=>k==='../../conditioned-sources.json'?raw['conditioned-sources.json']:read(k),L).one};
 }
 return {A,eng,read,prerequisites,high,inputs,model,n,top};
}
module.exports={open,moduleOf,replaceTogether};
