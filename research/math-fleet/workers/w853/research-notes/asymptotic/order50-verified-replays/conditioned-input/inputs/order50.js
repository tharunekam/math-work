"use strict";
function plain(source){const m={exports:{}},noRequire=id=>{throw Error('unexpected module '+id)};new Function('module','require',source)(m,noRequire);return m.exports;}
function open(read){
 const inflate=plain(read('original-upper/packed-replay.js')).inflate;
 const lower='source-and-inputs.json comparison-runtime.js bind-rows.js bind-even-reflection.js binding-small-moments51.js signed-quintic51.js joint-exp-shift.js reflected-cell51.js higher-row-moments.js early-second-moment.js row-inputs.json row-prices.js calibrate-scale.js derive-reflected-lags.js weighted-orphan-cut.js profile.json interpolation-shape.js'.split(' ');
 const upper=['production-inputs.json','v8-runtime.js','corrected-lattice.js'];
 function dict(dir,list){return Object.fromEntries(list.map(k=>{const path=dir+'/'+k;try{return [k,read(path)];}catch(e){return [k,inflate(read(path+'.gz.b64'))];}}));}
 const A={low:dict('original-low',lower),high:dict('original-upper',upper),more:JSON.parse(read('additional-sources.json')),local:JSON.parse(read('domain-generators.json')),previous:{},lowGrid:JSON.parse(read('variance-50-50-600.json'))};
 for(const k of ['prepare-lower.js','range-kernels.js'])A.more[k]=read(k);
 A.local['finite-energy-53/setup-domain.js']=read('setup50.js');A.local['finite-energy-50/make-medium55-signed.js']=read('make-medium50.js');
 const eng=plain(read('engine.js')),fac=plain(read('solver.js')),loc=plain(read('local-tools.js')),per=plain(read('row-cap-specialization.js')),row=plain(read('sorted-row-bounds.js')),cal=plain(A.low['calibrate-scale.js']),geo=plain(read('physical-overlap.js')).create(50,cal);
 geo.rows=L=>row.exactRows(50,L,cal);const d=JSON.parse(read('calibrated-50.json')),p=JSON.parse(read('prices-50.json'));
 function shell(L){if(!Number.isSafeInteger(L)||L<2||L%2||L>134)throw Error('exact energy must be even and in [2,134]');return {...per.make(50,L,A,d,p,eng,fac,loc,geo),p};}
 function equal(label,x,y){if(JSON.stringify(x)!==JSON.stringify(y))throw Error('replay mismatch '+label);}
 function inputs(part='full'){
  const report={n:50};const top=JSON.parse(A.high['production-inputs.json']),R=plain(A.high['v8-runtime.js']).runtime;
  if(part==='geometry'||part==='full'){const site=plain(read('finite-shape50.js')).verify(JSON.parse(A.low['profile.json']));equal('physical-site geometry',site,JSON.parse(read('site-proof.json')));
   const gathered=plain(read('gather50.js')).gather(A,read('setup50.js'));equal('raw calibration',gathered,JSON.parse(read('raw-calibration-50.json')));
   const T=R({sources:{...top.sources,...A.more,'calibration50.js':read('calibration50.js')},data:{...top.data,'inputs-58-60.json':gathered.inp}});
   const q=T.get('calibration50').verify();equal('natural/higher moments',q,JSON.parse(read('calibration50.json')));
   report.geometry=site.rows[0];report.natural=q.normalized[0];
  }
  if(part==='kernels'||part==='full'){const derived=eng.initial(50,A);equal('all generated source and data',derived,d);
   const K=eng.assemble(50,A,d),R0=K.runtime({sources:K.std,data:K.data});const low={rows:[R0.get('raw-variance-assignment').pricesForVariance(50,600,1700)],jointRows:[R0.get('joint-capacity-second').pricesForVariance(50,600,1700)]};equal('low fixed energy variance',low,A.lowGrid);
   report.kernelSources=Object.keys(derived.sources).length;report.kernelTables=Object.keys(derived.data).length;
  }
  if(part==='prices'||part==='full'){equal('assignment prices, lag projections, primitive Gram',eng.prices(50,A),p);report.prices=true;}
  if(!['geometry','kernels','prices','full'].includes(part))throw Error('unknown input portion');return report;
 }
 return {A,d,p,eng,shell,inputs};
}
module.exports={open};