'use strict';
function instantiate(base,raw,inputs,L){
 const core=base.model(inputs).core;
 const s=raw['graph49.js'].replace('function factory(read, L)','function factory(read, L,core)').replace("core=mod(read('kernel/shell49.js')).open(input),n=core.n","n=core.n").replace('[[11,6,7,8,6,11],[15,2,7,8,2,15],[8,9,7,8,17],[9,7,8,9,7,9]]','[[11,6,7,7,6,11],[15,2,7,7,2,15],[8,9,6,8,17],[9,7,8,8,7,9]]').replace("function standard(){return g.t.initial(JSON.parse(read('old-lists.json'))).map(trimmed);}","function standard(lists=[]){return g.t.initial(lists).map(trimmed);}");
 if(!s.includes('function standard(lists=[])')||s.includes("core=mod(read('kernel/shell49.js')).open(input)"))throw Error('source identity');
 const t=s.replace("old[gn]=mod(read('stronger-block-KL.js')).improve(old[gn]);","old[gn]=mod(read('stronger-block-KL.js').replaceAll('contributions.some(x=>x[0]<0n)','nums.some(v=>v<0n)')).improve("+JSON.stringify(raw.fastBlock)+");").replace('[[11,6,7,7,6,11],[15,2,7,7,2,15],[8,9,6,8,17],[9,7,8,8,7,9]]','[[16,8,8,16],[20,4,4,20],[14,10,10,14],[12,12,12,12],[8,9,6,8,17],[11,6,7,7,6,11],[15,2,7,7,2,15],[9,7,8,8,7,9]]');
 if(!t.includes("nums.some(v=>v<0n)")||!t.includes('[16,8,8,16]'))throw Error('optimized tangent hooks');
 const b=t.replace('return {scalar,standard,seeds,seedList,search,close};',`function cachedBank(anchors){return anchors.map(({f,which})=>{if(f.length!==n||f[0]!==0||new Set(f).size!==n||f.some(x=>!Number.isSafeInteger(x)||x<0||x>=n)||!part[which])throw Error('anchor format');return trimmed(g.t.plane(f,part[which]));});} return {scalar,standard,seeds,seedList,search,close,cachedBank};`);const m={exports:{}};function chunk(source){
 const change=(a,b)=>{if(source.split(a).length!==2)throw Error('resumable graph hook '+a);source=source.replace(a,b);};
 change('function close(words){','function close(words,previous=null,budget=Infinity){');
 change('let live=words.map((_,i)=>i),planes=[],minimum=null;','let live=previous?previous.live:words.map((_,i)=>i),planes=previous?previous.planes:[],minimum=previous?previous.minimum:null;const stop=planes.length+budget;');
 change('while(live.length){const first=live[0];','while(live.length&&planes.length<stop){const first=live[0];');
 change('return {covered:true,leaves:words.length,minimum,planes};','return live.length?{pending:true,live,planes,minimum}:{covered:true,leaves:words.length,minimum,planes};');
 return source;
 };new Function('module',chunk(b))(m);
 return m.exports.factory(k=>{const v=raw[k];if(typeof v!=='string')throw Error(k);return v;},L,core);
}
module.exports={instantiate};