"use strict";
function verify(read,L,scalarPath,groups,receipts){
 const mod=s=>{const m={exports:{}};new Function('module',s)(m);return m.exports;},get=k=>JSON.parse(read(k));
 const src=mod(read('engine/graph49.js')),O=src.factory(k=>read('engine/'+k),L);const data=src.factory(k=>read('engine/'+k),L).scalar(),expect=get(scalarPath);
 const equal=(a,b,msg)=>{if(JSON.stringify(a)!==JSON.stringify(b))throw Error(msg+' at L='+L);};
 equal(data,expect,'scalar threshold');if(!data.local.failures.length||!data.cuts.some(c=>!c[6]))return {L,mode:'scalar',covered:true};
 const std=O.standard();let refs=std;for(const [start,n,path] of groups){const a=O.seeds(start,start+n);equal(a,get(path),'support chunk '+start);refs=refs.concat(a);}
 const q=O.search(data,refs),cl=O.close(q.words),out={n:49,L,visits:q.stats.reduce((s,r)=>s+r.visits,0),stats:q.stats,leaves:q.words.length,closure:cl};
 if(receipts){equal(out,get(receipts),'terminal support and word counts');if(!cl.covered)throw Error('nonempty uncovered remainder');}
 return out;
}module.exports={verify};