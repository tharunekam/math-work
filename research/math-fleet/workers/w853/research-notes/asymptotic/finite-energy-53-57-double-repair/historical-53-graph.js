"use strict";
function replay53(A,d,engine,oldGraph,L=58){
 const n=53,K=engine.assemble(n,A,d),sources={...K.std},data={...K.data};
 for(const [k,s] of Object.entries(oldGraph)){const local=k.split('/').at(-1),target=k.startsWith('arithmetic/')?'../../'+k:local;if(k.endsWith('.js')){sources[target]=s;sources[local]=s;}else{data[target]=JSON.parse(s);data[local]=data[target];}}
 const E=K.runtime({sources,data}),t=E.get('tangent-references53'),controls=data['order53-selections.json'][L],row=JSON.parse(A.previous['first-53-data/priced-local-'+L+'.json']),cuts=JSON.parse(A.previous['first-53-data/cuts-'+L+'.json']),
  g=E.get('primitive-gram53').gram(n),test=t.features(L,row,cuts,t.initial()),rows=[];
 const res=E.get('standard-enumeration').enumerate(n,L,test.C,test.tests,controls.directions,g,E.get('exact-energy-path').visit,E.get('past-gram').context,f=>rows.push(f.slice()));
 if(res.visits!==controls.visits||res.leaves!==controls.leaves)throw Error('historical graph disjoint coverage');
 const least=t.cover(L,rows,controls.planes);
 const prior=JSON.parse(A.previous['first-53-data/tangents-'+L+'.json']);
 if(prior.minimumBillionths!==least||prior.certified!==rows.length||prior.remaining!==0||prior.leaves!==rows.length)throw Error('historical tangent coverage');
 return {n,L,visits:res.visits,leaves:res.leaves,planes:controls.planes.length,slackBillionths:least,rawCells:res.cells};
}
module.exports={replay53};