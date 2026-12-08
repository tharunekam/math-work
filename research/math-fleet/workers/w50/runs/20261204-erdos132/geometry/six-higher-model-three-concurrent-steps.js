'use strict';
const {splitWords}=require('./six-higher-model-one-concurrent-steps.js');
const {isolates}=require('./six-higher-model-nine-real-census.js');
function modelThreeSupports(rows){if(rows.length!==469)throw Error('incomplete record bank');const indexed=rows.map((q,i)=>({...q,word:[i]})),pieces=splitWords(indexed);return pieces.filter(q=>q.words.length>=4).map(q=>({poly:q.poly,recordIds:q.words.map(w=>w[0]),realRoots:isolates(q.poly.map(BigInt)).map(x=>x.map(String))})).filter(q=>q.realRoots.length);}
module.exports={modelThreeSupports};
if(require.main===module){const rows=Array.from({length:47},(_,i)=>require('./six-higher-model-three-step/records-'+String(i*10).padStart(3,'0')+'.json')).flat();console.log(JSON.stringify(modelThreeSupports(rows)));}
