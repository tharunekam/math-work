"use strict";
function moduleOf(source){const m={exports:{}};new Function('module',source)(m);return m.exports;}
function open(read,n){
 const inflate=moduleOf(read('production-upper/packed-replay.js')).inflate;
 function get(dir,k){try{return read(dir+'/'+k);}catch(_){return inflate(read(dir+'/'+k+'.gz.b64'));}}
 const lowList='source-and-inputs.json comparison-runtime.js bind-rows.js bind-even-reflection.js binding-small-moments51.js signed-quintic51.js joint-exp-shift.js reflected-cell51.js higher-row-moments.js early-second-moment.js row-inputs.json row-prices.js calibrate-scale.js derive-reflected-lags.js weighted-orphan-cut.js profile.json interpolation-shape.js'.split(' ');
 const highList='production-inputs.json v8-runtime.js corrected-lattice.js'.split(' ');
 const dict=(dir,ls)=>Object.fromEntries(ls.map(k=>[k,get(dir,k)])), previous={};
 const prev=n===53?['primary-high','local-72-74',...Array.from({length:8},(_,i)=>56+2*i).flatMap(L=>['cuts-'+L,'priced-local-'+L,'tangents-'+L])]:n===54?['local','dense-62','plain-prices']:n===55?[58,60,62,64,66,68,70,74,76].map(L=>'55-'+L):[];
 for(const k of prev)previous['first-'+n+'-data/'+k+'.json']=read('original-'+n+'/'+k+'.json');
 const A={low:dict('production-low',lowList),high:dict('production-upper',highList),more:JSON.parse(read('additional-sources.json')),local:JSON.parse(read('domain-generators.json')),previous};
 const code={engine:moduleOf(read('engine.js')),solver:moduleOf(read('solve.js')),local:moduleOf(read('rebuild-local.js')),graph:moduleOf(read('historical-53-graph.js')),continuation:moduleOf(read('continuation.js')),staticOverlays:JSON.parse(read('static-overlays.json')),graphInputs:n===53?JSON.parse(read('graph-sources-and-inputs.json')):{}};
 const sd=n===56?55:n;
 const saved={calibrated:JSON.parse(read('calibrated/calibrated-'+sd+'.json')),priced:JSON.parse(read('calibrated/prices-'+n+'.json'))};
 return {A,code,saved};
}
function verify(read,n,options){const o=open(read,n);return moduleOf(read('verify-order.js')).verifyOrder(n,o.A,o.code,o.saved,options);}
module.exports={verify,open};
