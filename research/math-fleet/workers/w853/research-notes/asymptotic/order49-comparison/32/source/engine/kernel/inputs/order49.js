"use strict";function moduleOf(s){const m={exports:{}};new Function('module','require',s)(m,()=>{throw Error('unbound standalone import')});return m.exports;}
function open(read){
 const parent=moduleOf(read('prior/order50.js')).open(k=>read('prior/'+k)),n=49;
 const A={...parent.A,more:{...parent.A.more,'prepare-lower.js':read('prepare-lower49.js')},local:{...parent.A.local,'finite-energy-53/setup-domain.js':read('setup49.js'),'finite-energy-49/make-medium55-signed.js':read('make-medium49.js')}};
 const data=JSON.parse(A.high['production-inputs.json']),vm=moduleOf(A.high['v8-runtime.js']).runtime;
 function prerequisites(){const geo=moduleOf(read('finite-shape49.js').replace('if(require.main===module)','if(false)')).verify(JSON.parse(A.low['profile.json'])),gather=moduleOf(read('prior/gather50.js')).gather(A,read('setup49.js')),eng=vm({sources:{...data.sources,...A.more,'calibration49.js':read('calibration49.js')},data:{...data.data,'inputs-58-60.json':gather.inp}}),cal=eng.get('calibration49').verify();return {geometry:geo,calibration:cal,gather};}
 function inputs(){const eng=parent.eng,derived=eng.initial(n,A),pack=eng.assemble(n,A,derived),K=pack.runtime({sources:pack.std,data:pack.data}),v={rows:[K.get('raw-variance-assignment').pricesForVariance(n,600,1700)],jointRows:[K.get('joint-capacity-second').pricesForVariance(n,600,1700)]};const p=eng.prices(n,A);return {derived,lowGrid:v,p};}
 return {A,eng:parent.eng,prerequisites,inputs};
}
module.exports={open};