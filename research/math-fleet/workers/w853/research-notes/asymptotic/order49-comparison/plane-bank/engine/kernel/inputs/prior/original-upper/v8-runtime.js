"use strict";
function runtime(packet) {
 const sources={...packet.sources},data={...packet.data},cache=new Map(),logs=[],proc={argv:[]};
 function filename(k){k=String(k).replace(/^\.\//,'');return /\.(json|js)$/.test(k)?k:k+'.js';}
 const fs={readFileSync(name){const k=filename(name);if(k in sources)return sources[k];if(k in data)return JSON.stringify(data[k]);throw Error('missing file '+k);},writeFileSync(name,value){const k=filename(name);if(k.endsWith('.js'))sources[k]=value;else data[k]=JSON.parse(value);}};
 function assert(ok,msg){if(!ok)throw Error(msg||'assertion');}
 assert.equal=(x,y)=>assert(x===y);assert.deepEqual=(x,y)=>assert(JSON.stringify(x)===JSON.stringify(y));assert.deepStrictEqual=assert.deepEqual;
 function get(name){
  if(name==='node:fs'||name==='fs')return fs;
  if(['node:assert/strict','assert'].includes(name))return assert;
  if(['node:path','path'].includes(name))return {join:(...a)=>a.filter(x=>x&&x!=='.').join('/'),resolve:(...a)=>a.filter(x=>x&&x!=='.').join('/')};
  const k=filename(name);if(k.endsWith('.json')){if(!(k in data))throw Error('missing data '+k);return data[k];}
  if(cache.has(k))return cache.get(k).exports;
  if(!(k in sources))throw Error('missing source '+k);
  const m={exports:{}};cache.set(k,m);new Function('module','require','process','console','__dirname','__filename',sources[k])(m,get,proc,{log:(...a)=>logs.push(a.join(' ')),error:()=>{}},'.',k);return m.exports;
 }
 get.resolve=filename;
 function call(name,...args){proc.argv=['node',name,...args.map(String)];logs.length=0;cache.delete(filename(name));get(name);if(!logs.length)return null;try{return JSON.parse(logs.at(-1))}catch(_){return logs.at(-1)}}
 return {get,call,sources,data,logs};
}
module.exports={runtime};
