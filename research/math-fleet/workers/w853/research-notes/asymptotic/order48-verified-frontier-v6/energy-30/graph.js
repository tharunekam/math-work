'use strict';
function instantiate(base,raw,inputs,L){
 const core=base.model(inputs).core;
 const s=raw['graph49.js'].replace('function factory(read, L)','function factory(read, L,core)').replace("core=mod(read('kernel/shell49.js')).open(input),n=core.n","n=core.n").replace('[[11,6,7,8,6,11],[15,2,7,8,2,15],[8,9,7,8,17],[9,7,8,9,7,9]]','[[11,6,7,7,6,11],[15,2,7,7,2,15],[8,9,6,8,17],[9,7,8,8,7,9]]').replace("function standard(){return g.t.initial(JSON.parse(read('old-lists.json'))).map(trimmed);}","function standard(lists=[]){return g.t.initial(lists).map(trimmed);}");
 if(!s.includes('function standard(lists=[])')||s.includes("core=mod(read('kernel/shell49.js')).open(input)"))throw Error('source identity');
 const m={exports:{}};new Function('module',s)(m);
 return m.exports.factory(k=>{const v=raw[k];if(typeof v!=='string')throw Error(k);return v;},L,core);
}
module.exports={instantiate};