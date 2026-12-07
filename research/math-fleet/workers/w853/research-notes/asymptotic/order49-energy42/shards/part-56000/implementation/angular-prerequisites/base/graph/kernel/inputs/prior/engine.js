"use strict";
function moduleOf(source){const m={exports:{}};new Function('module',source)(m);return m.exports;}
function initial(n,A){
 const low=JSON.parse(A.low['source-and-inputs.json']),old=JSON.parse(A.high['production-inputs.json']),medium=moduleOf(A.high['corrected-lattice.js']),runtime=moduleOf(A.high['v8-runtime.js']).runtime;
 const d=n<=54?'finite-energy-'+n:'finite-energy-55-57',src={...old.sources,...A.more};
 const anchor=n<=53?'finite-energy-53':'finite-energy-55-57';let setup=A.local[anchor+'/setup-domain.js'];
 if(n===54)setup=setup.replace('prep(55,57)','prep(54,54)').replace('generate(55,57,inp)','generate(54,54,inp)');
 const tag=n<=54?n+'-'+n:n===57?'57-57':'55-56',maker=n===53?'make-medium53.js':n===54?'make-medium54.js':'make-medium55-signed.js';
 src['setup-here.js']=setup;src['make-here.js']=A.local[d+'/'+maker];src['cutoff-61-medium.js']=medium.repairTemplate(src['cutoff-61-medium.js']);
 const E=runtime({sources:src,data:old.data});E.call('setup-here');E.get('range-kernels');const ns=tag.split('-').map(Number);E.call('prepare-lower',...ns);E.call('make-here',...ns);
 const mk='medium-'+tag+'.js',tail='eig.low,traceC,add(z,varV))';if(E.sources[mk].split(tail).length!==2)throw Error('signed tail');
 E.sources[mk]=E.sources[mk].replace(tail,'eig.low,traceC,add(signedOp,varV))');
 const delta={sources:{},data:{}};for(const [k,v] of Object.entries(E.sources))if(v!==src[k]&&k!=='setup-here.js'&&k!=='make-here.js')delta.sources[k]=v;for(const [k,v] of Object.entries(E.data))if(k==='inputs-58-60.json'||k.includes(tag)||k==='certified-raw-tiers.json')delta.data[k]=v;
 return delta;
}
function assemble(n,A,derived){
 const low=JSON.parse(A.low['source-and-inputs.json']),top=JSON.parse(A.high['production-inputs.json']),runtime=moduleOf(A.high['v8-runtime.js']).runtime,tag=n<=54?n+'-'+n:n===57?'57-57':'55-56';
 const sources={...top.sources,...A.more,...derived.sources};
 for(const k of ['energy-costs-capacity.js','energy-costs-joint.js','lattice-raw-price.js','lattice-joint-price.js','primitive-assignment.js','primitive-gram53.js','past-assignment.js','past-gram.js','exact-energy-path.js'])sources[k]=low.sources[k];
 const E=runtime({sources,data:{...top.data,...derived.data}});
 E.sources['strengthen-here.js']=A.more['strengthen-primitives.js'].replace('medium-51-51.js','medium-'+tag+'.js').replace('N!==51','N!=='+n);
 E.call('strengthen-here');
 const name='medium-primitive-54.js',med=E.sources[name],sig=' return {gain,independent,headSlope',ix=med.indexOf(sig),old=low.sources['threshold-module.js'],i0=old.indexOf(' function thresholds(goal){'),i1=old.indexOf(' return {thresholds,gain',i0);
 if(ix<0||i0<0||i1<i0||med.includes('mul(q(1,4),dumb(a,b,v),invN)')||med.includes('const x=opx,z=mul(min(rawF'))throw Error('positive/connected and source anchors');
 E.sources['threshold-module.js']=med.slice(0,ix)+old.slice(i0,i1)+med.slice(ix).replace(sig,' return {thresholds,gain,independent,headSlope');
 let std={...E.sources};const L=A.low;
 const advanced=moduleOf(L['bind-rows.js']).bind(std,L,L['binding-small-moments51.js'],L['signed-quintic51.js'],L['higher-row-moments.js'],L['early-second-moment.js']);
 for(const s of [std,advanced])s[name]=s[name].replace('return {gain,independent,headSlope','return {deltaSq,maxRow,gain,independent,headSlope');
 for(const k of ['signed-quintic51.js','joint-exp-shift.js'])std=moduleOf(L[k]).adapt(std);
 for(const bucket of [std,advanced]){const old='pr=result.empty?null:result',orig='const result=require("./primitive-assignment").bounds(row,lower,upper),'+old;const dst='const result=row.disabled?null:require("./primitive-assignment").bounds(row,lower,upper),pr=!result||result.empty?null:result';if(bucket[name].split(orig).length!==2)throw Error('optional primitive marker');bucket[name]=bucket[name].replace(orig,dst);}
 return {runtime,tag,std,advanced,data:E.data};
}
function prices(n,A){
 const lm=A.low,U=JSON.parse(lm['row-inputs.json']),P=JSON.parse(lm['source-and-inputs.json']),rt=moduleOf(lm['comparison-runtime.js']).runtime,pr='research-notes/asymptotic/';
 const row=moduleOf(lm['row-prices.js'].replace('const n=52,N=','const n='+n+',N=')).buildPrices(rt,P,U,moduleOf(lm['calibrate-scale.js']));
 const src={...U.sources,...P.sources};src['ref-lag.js']=lm['derive-reflected-lags.js'].replace('const n=52,','const n='+n+',');src[pr+'weighted-orphan-cut.js']=lm['weighted-orphan-cut.js'];src[pr+'energy-costs-capacity.js']=P.sources['energy-costs-capacity.js'];
 const lag=rt({sources:src,data:P.data}).call('ref-lag',114);
 const gram=rt(P).get('primitive-gram53').gram(n);
 return {row,lag,gram};
}
module.exports={moduleOf,initial,assemble,prices};
