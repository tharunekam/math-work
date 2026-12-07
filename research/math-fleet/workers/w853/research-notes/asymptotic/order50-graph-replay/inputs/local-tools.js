"use strict";
function localTools(n,A,derived,eng){
 const K=eng.assemble(n,A,derived),old=JSON.parse(A.low['source-and-inputs.json']).sources;
 const sources={...K.std};
 for(const name of ['primitive-assignment65','past-assignment65','local-primitive-54','dense-local-primitive54','dense-lattice-small-low','dense-lattice-small-high'])sources[name+'.js']=old[name+'.js'];
 for(const name of ['local-primitive-54.js','dense-local-primitive54.js'])sources[name]=sources[name].replace('const n=52,','const n='+n+',').replace('small-fine-probe-52.js','small-fine-probe-'+n+'.js').replace("require('./inputs-58-60.json').records[0]","require('./inputs-58-60.json').records.find(x=>x.order===n)");
 const R=K.runtime({sources,data:K.data});R.call('prepare-small-order',n);R.call('prepare-small-coarse',n);
 function coarse(L,U=L){return R.call('coarse-small-panel',n,L,U);}
 function priced(L,past,dense,gram){const m=R.get('small-fine-probe-'+n),a=Math.floor(100000*L/(n*n)),b=a+1,p=m.prepare(m.q(a,100000),m.q(b,100000));
  const spec=[a,b,m.floorMicro(p.data.vmin)-1,m.ceilMicro(p.data.vmax)+1,m.ceilMicro(p.data.square)+1],rec=K.data['inputs-58-60.json'].records.find(r=>r.order===n);
  const score=R.get('lattice-small-high').lowerPanel(n,...spec,rec,{onlyIngredients:true}).f;const key=past?'past-assignment':'primitive-assignment';
  R.data['temporary-local-'+L+'.json']={n,L,spec};R.data['primitive-local-price-'+L+'.json']=R.get(key).table(n,L,gram,score);
  if(dense)R.data['primitive-local65-price-'+L+'.json']=R.get(key+'65').table(n,L,gram,score);
  return R.call(dense?'dense-local-primitive54':'local-primitive-54',L,'temporary-local-'+L+'.json');
 }
 return {coarse,priced};
}
module.exports={localTools};