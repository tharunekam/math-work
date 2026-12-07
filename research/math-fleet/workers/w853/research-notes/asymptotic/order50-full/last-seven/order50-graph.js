"use strict";
function mod(source){const m={exports:{}};new Function('module',source)(m);return m.exports;}
function open(read){
 const core=mod(read('inputs/order50.js')).open(p=>read('inputs/'+p)),A=core.A,n=50,O=JSON.parse(read('inputs/graph-sources-and-inputs.json')),history=JSON.parse(O[Object.keys(O).find(k=>k.endsWith('/order53-selections.json'))]);
 const N=mod(read('fixed/graph-features.js')),G=N.factory(A,core.d,O,core.eng),primary=JSON.parse(read('fixed/references/reference-planes.json')),centres=JSON.parse(read('anchor-centres.json'));
 if(primary.length!==11||centres.length!==42)throw Error('fixed tangent dimensions');
 const staged=centres.map(v=>G.t.plane(v.f)).map(({base,cost})=>({base,cost}));
 function materialize(L){const one=core.shell(L),row=one.T.priced(L,true,true,one.p.gram),cuts=row.failures.length?one.M.thresholds(L,row):[];return {n,L,local:row,cuts};}
 // The enumeration graph uses the original past Gram upper. Its augmented tangent
 // features each come from a genuine global supporting inequality, so one basis
 // coordinate alone is an admissible ruling-out direction for every added plane.
 function enumerate(L,s,extra=staged){
  const K=core.eng.assemble(n,A,core.d),sources={...K.std},data={...K.data};
  for(const [k,b] of Object.entries(O)){const name=k.split('/').at(-1),p=k.startsWith('arithmetic/')?'../../'+k:name;if(k.endsWith('.js')){sources[name]=b;sources[p]=b;}else{data[name]=JSON.parse(b);data[p]=data[name];}}
  const R=K.runtime({sources,data}),g=R.get('primitive-gram53').gram(n);
  const refs=[...primary,...extra],features=G.t.features(L,s.local,s.cuts,refs),dim=6+refs.length,axes=[],seen=new Set();
  function add(a){const x=Array.from({length:dim},(_,i)=>a[i]||0),key=x.join(',');if(x.some(v=>v)&&!seen.has(key)){axes.push(x);seen.add(key);}}
  for(const a of history[58].directions)add(a);for(let h=0;h<dim;h++){const a=Array(dim).fill(0);a[h]=1;add(a);}
  const words=[],used=new Set(),stats=[];
  for(let j=0;j<features.tests.length;j+=24){const tests=features.tests.slice(j,j+24);stats.push(R.get('standard-enumeration').enumerate(n,L,features.C,tests,axes,g,R.get('exact-energy-path').visit,R.get('past-gram').context,word=>{const key=word.join(',');if(!used.has(key)){used.add(key);words.push(word.slice());}}));}
  return {statistics:stats,words};
 }
 function close(L,s){const f=enumerate(L,s),c=mod(read('fixed/cover-leaves.js')).cover(n,L,G.t,f.words);return {n,L,statistics:f.statistics,leaves:c.leaves,planes:c.planes,minimumBillionths:c.minimumBillionths};}
 return {core,A,G,materialize,enumerate,close,staged};
}
module.exports={open};