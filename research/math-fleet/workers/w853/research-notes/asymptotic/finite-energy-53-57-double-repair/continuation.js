"use strict";
function continuation(n,A,derived,E,overlays){
 const K=E.assemble(n,A,derived),folder=n===53?'finite-energy-53':'finite-energy-55-57',sources={...K.std};
 for(const [path,s] of Object.entries(overlays))if(path.startsWith(folder+'/'))sources[path.split('/').at(-1)]=s;
 if(n===54)sources['static55.js']=sources['static55.js'].replace('raw=data(55,57),v=build(55,57,inp,raw)','raw=data(54,54),v=build(54,54,inp,raw)');
 const R=K.runtime({sources,data:K.data});R.get('range-kernels');R.call('static55');
 const capacity=R.data['high-capacity-58.json'];
 if(capacity.staticFrom!=='.126')throw Error('capacity domain');
 let reflected=R.data['high-cut-58.json'],terminal=null;
 if(n===53){
  const base=sources['full-odd-block-conditional.js'],a='const caps=[25,35,45,48,50,52,53,54,55]';
  if(base.split(a).length!==2)throw Error('53 odd cap grid');
  R.sources['full-static.js']=base.replace(a,'const caps=[55,57,60,70,85,100,126]');R.data['full-static-result.json']=R.call('full-static',53);
  const k=sources['high-reflected53.js'],start=k.indexOf("const cp=require('node:child_process')"),end=k.indexOf('const rows=[];',start);if(start<0||end<start)throw Error('process bridge');
  R.sources['high-reflected53.js']=k.slice(0,start)+"const full=require('./full-static-result.json');\n"+k.slice(end);reflected=R.call('high-reflected53');
 }
 if(n===57)terminal=R.call('last-reflection-57');
 if(reflected.interval.join(',')!=='.054,.126'||(n===57&&terminal.interval[0]!=='170/3249'))throw Error('reflected domain');
 return {capacity,reflected,terminal};
}
module.exports={continuation};