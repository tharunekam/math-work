"use strict";
function verify(read,opts={}){
 const moduleOf=s=>{const m={exports:{}};new Function('module',s)(m);return m.exports;},json=k=>JSON.parse(read(k));
 const same=(label,a,b)=>{if(JSON.stringify(a)!==JSON.stringify(b))throw Error('exact replay mismatch '+label);};
 const graphCore=moduleOf(read('stronger-graph.js')).open(read),N=graphCore.N,core=N.core;
 const compiledCondition=moduleOf(read('conditioned-direct.js')),ang=moduleOf(read('production-finite-tail.js')),curve=moduleOf(read('sharp-gain.js'));
 const full=opts.fullInputs!==false;let domain=null;
 if(full){domain=core.inputs('full');same('order-50 angular degree certificate',moduleOf(read('angular-certificate/angular/angular-100.cjs')).verify(50,50),json('angular-data.json'));const generated=N.G.t.initial(json('fixed/references/ref-centres.json')).map(({base,cost})=>({base,cost}));same('11 fixed supporting planes',generated,json('fixed/references/reference-planes.json'));}
 function unpackRefs(prefix){let r=[];const z=json(prefix+'/parts.json');for(let j=0;j<z.length;j++)r.push(...json(prefix+'/part-'+j+'/planes-'+(prefix==='refs28'?8*j:5*j)+'.json'));return r;}
 const part28=unpackRefs('refs28'),part44=unpackRefs('refs44');
 if(full){
  const a=graphCore.refs(json('refs28/centres.json'));same('28 six-block supports',a,part28);
  const p=[11,6,8,8,6,11],b=json('refs44/centres.json').map(c=>{const z=graphCore.G.t.plane(c.f,p);return {base:z.base,cost:z.cost};});same('44 targeted six-block supports',b,part44);
 }
 const idx=json('shells/index.json'),results=[];
 for(const L of (opts.energies||idx)){
  if(!idx.includes(L))throw Error('unsupported energy '+L);const shellGraph=moduleOf(read('stronger-graph.js')).open(read),freshN=shellGraph.N,shellCore=freshN.core;const dir='shells/'+L+'/',saved=json(dir+'scalar.json'),q=compiledCondition.run(shellCore,read,L).one,loc=q.T.priced(L,true,true,core.p.gram),coarse=loc.failures.length?q.M.thresholds(L,loc):[];
  same(L+' local prices',loc,saved.local);let cuts=coarse;
  if(L>=62){
   let actual;if(L===62)actual=q.M.direct(L,0,true);else{
    const get=k=>k==='inputs/solver.js'?curve.solver(read(k)):read(k),O=moduleOf(read('inputs/order50.js')).open(k=>get('inputs/'+k));
    const v=curve.bind(ang.strengthen(O,json('angular-data.json')));actual=compiledCondition.run(v,get,L).direct();
   }
   same(L+' direct corridor',actual,json(dir+'direct.json'));
   const intervals=[];for(const x of actual.missing){if(intervals.length&&intervals.at(-1)[1]===x[0])intervals.at(-1)[1]=x[1];else intervals.push(x.slice(0,2));}same(L+' uncovered intervals',intervals,saved.intervals);
   cuts=[];for(const cr of coarse)if(!cr[6])for(const [l,h] of intervals){const a=Math.max(l,cr[0]),b=Math.min(h,cr[1]);if(a<b)cuts.push([a,b,...cr.slice(2)]);}
  }else if(saved.coarse)cuts=coarse.filter(x=>!x[6]);
  if(saved.coarse)same(L+' original scalar bins',coarse,saved.coarse);same(L+' restricted scalar bins',cuts,saved.cuts);
  const a=freshN.enumerate(L,{local:loc,cuts},[...freshN.staged,...part28,...part44]),gr=json(dir+'graph.json');same(L+' enumeration counts',a.statistics,gr.statistics);if(a.words.length!==gr.count)throw Error('graph words '+L);
  for(let j=0;j<gr.trees.length;j++){const words=a.words.slice(4000*j,4000*(j+1)).map(f=>f.flatMap((v,i)=>v===i?[]:[i,v]));same(L+' ordered words '+j,words,json(dir+'words/'+j+'/words-'+4000*j+'.json'));}
  if(gr.trees.length!==Math.ceil(a.words.length/4000))throw Error('word pagination');
  const result=shellGraph.close(L,a.words);same(L+' all six-block tangent elevations',result,json(dir+'cover.json'));if(!result.success||result.leaves!==a.words.length)throw Error('unclosed energy');
  if(result.leaves&&BigInt(result.minimumBillionths)*640000n<=1000000000n*BigInt(L))throw Error('target strictness');
  const out={L,states:a.statistics.reduce((t,r)=>t+r.visits,0),leaves:result.leaves,planes:result.planes.length,minimumBillionths:result.minimumBillionths};if(opts.onEnergy)opts.onEnergy(out);results.push(out);
 }
 return {n:50,energies:results,fullInputs:full,domain};
}
module.exports={verify};