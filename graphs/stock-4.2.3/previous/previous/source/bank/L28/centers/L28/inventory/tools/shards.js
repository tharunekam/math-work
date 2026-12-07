'use strict';
function prepare(base,raw,inputs,graph,apply,fast,exact,L,lists,spectral,intersect,limit){
 const G=graph.instantiate(base,apply(raw,fast),JSON.parse(JSON.stringify(inputs)),L),original=G.scalar(),retained=spectral?intersect(original,spectral):original,planes=G.standard(lists).concat([exact]),terminal=G.search(retained,planes,limit);
 return {G,original,retained,planes,terminal};
}
function chunk(G,words,offset,size){
 const subset=words.slice(offset,offset+size);if(offset<0||offset>=words.length||size<=0||!Number.isSafeInteger(offset)||!Number.isSafeInteger(size))throw Error('shard');const closure=G.close(subset);return {offset,size:subset.length,closure};
}
function combine(chunks,count){let at=0,minimum=null;for(const v of chunks){if(v.offset!==at||v.size<1||v.closure.leaves!==v.size||!v.closure.covered||BigInt(v.closure.minimum)<=0n)throw Error('incomplete terminal coverage');at+=v.size;const m=BigInt(v.closure.minimum);if(minimum===null||m<minimum)minimum=m;}if(at!==count)throw Error('archive count');return {leaves:at,minimum:minimum===null?null:String(minimum),covered:true};}module.exports={prepare,chunk,combine};
