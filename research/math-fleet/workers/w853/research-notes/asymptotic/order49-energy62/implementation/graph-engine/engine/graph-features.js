"use strict";
function factory(A,d,oldG,eng,n=50){
 const K=eng.assemble(n,A,d),sources={...K.std},data={...K.data};for(const [k,s] of Object.entries(oldG)){
  const name=k.split('/').at(-1),target=k.startsWith('arithmetic/')?'../../'+k:name;if(k.endsWith('.js')){sources[target]=s;sources[name]=s;}else{data[target]=JSON.parse(s);data[name]=data[target];}
 }
 const k='tangent-references53.js';let ts=sources[k].replace('const n=53,','const n='+n+',').replace('input.records[0]',"input.records.find(x=>x.order===n)").replace('function initial(){','function initial(lists=[]){').replace('[[],[1,3],[1,4],[1,5],[1,6],[2,4],[2,5],[2,6],[3,5],[3,6]].map','lists.map').replace('module.exports={initial,features,cover};','module.exports={initial,features,cover,plane};');sources[k]=ts;
 const E=K.runtime({sources,data}),t=E.get('tangent-references53'),en=E.get('standard-enumeration'),g=E.get('primitive-gram53').gram(n);
 return {t,run(L,row,cuts,refs,axes,limit){const v=t.features(L,row,cuts,refs),dim=6+refs.length,shape=axes.map(a=>a.slice(0,dim)),dirs=Array.from(new Map(shape.filter(a=>a.some(x=>x)).map(a=>[a.join(','),a])).values());const leaves=[];
 if(v.tests.length===0)return {L,immediate:true};const control=en.enumerate(n,L,v.C,v.tests,dirs,g,E.get('exact-energy-path').visit,E.get('past-gram').context,(f)=>{leaves.push(f.slice());if(leaves.length>limit)throw Error('graph leaf maximum exceeded '+L+' '+limit)});return {L,control,leaves};}};
}
module.exports={factory};