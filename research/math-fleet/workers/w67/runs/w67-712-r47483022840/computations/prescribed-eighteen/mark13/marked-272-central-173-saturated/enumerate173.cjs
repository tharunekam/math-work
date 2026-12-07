'use strict';
const f=require('./filter.cjs'),p=require('./all-weighted.cjs'),alt=require('./all-alternate.cjs'),{physicalResult}=require('./colour.cjs');
function enumerateProfile(word,outsiders,excess){
 const {system}=require('./restoration.cjs'),z=f.prepareCore(word,outsiders);let result=null;
 f.coreFilter(z,(e,L,H,need)=>{if(e.some((v,i)=>v!==excess[i]))return;
  const a=p.restoreWeights(z,e,L,H,need,1000000),b=alt.colourModel(z,e,L,H,need,1000000);
  if(a.limited||b.cut)throw Error('open enumeration');
  const norm=arr=>[...new Set(arr.map(x=>[x.join(''),x.map(v=>(v>>1)|(v&1)<<1).join('')].sort()[0]))].sort();
  const x=norm(a.answers),y=norm(b.answers);if(JSON.stringify(x)!==JSON.stringify(y))throw Error('labelled colour mismatch');
  const words=x.map(s=>physicalResult(z,outsiders,Array.from(s,Number)).word);
  result={primaryNodes:a.nodes,colourNodes:a.colourNodes,altNodes:b.nodes,words};
 });return result;
}
module.exports={enumerateProfile};
