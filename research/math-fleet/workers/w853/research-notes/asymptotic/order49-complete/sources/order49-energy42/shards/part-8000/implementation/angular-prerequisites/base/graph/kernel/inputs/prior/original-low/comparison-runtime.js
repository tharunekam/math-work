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
 function call(name,...args){proc.argv=['node',name,...args.map(String)];logs.length=0;cache.delete(filename(name));get(name);return logs.length?JSON.parse(logs.at(-1)):null;}
 return {get,call,sources,data};
}
function local52(packet,gram,L,mode) {
 const E=runtime(packet),n=52,m=E.get('small-fine-probe-52'),a=Math.floor(1e5*L/n**2),b=a+1,p=m.prepare(m.q(a,1e5),m.q(b,1e5));
 const spec=[a,b,m.floorMicro(p.data.vmin)-1,m.ceilMicro(p.data.vmax)+1,m.ceilMicro(p.data.square)+1],r=E.data['inputs-58-60.json'].records[0],h=E.get('lattice-small-high').lowerPanel(n,...spec,r,{onlyIngredients:true}).f;
 const price=E.get('past-assignment').table(n,L,gram,h);E.data['primitive-local-price-'+L+'.json']=price;
 if(mode==='dense')E.data['primitive-local65-price-'+L+'.json']=E.get('past-assignment65').table(n,L,gram,h);
 E.data['local-'+L+'.json']={n,L,spec};
 const local=E.call(mode==='dense'?'dense-local-primitive54':'local-primitive-54',L,'local-'+L+'.json');
 let cuts=null;
 if(local.failures.length){E.data['priced-local-'+L+'.json']=local;E.data['primitive-price-'+L+'.json']=price;cuts=E.call('threshold-grid',L);}
 return {n,L,mode,local,price,cuts};
}
function direct52(packet,gram,L,mode) {
 const E=runtime(packet),n=52,f='raw.json';E.data[f]={n,L,failures:[{rawMinimum:0}]};
 const price=mode==='base'?null:E.get(mode==='past'?'past-assignment':'primitive-assignment').table(n,L,gram);
 if(price)E.data['primitive-price-'+L+'.json']=price;
 const out=E.call(mode==='base'?'energy-reflected-direct':'direct-primitive-54',f,'coarse');
 return {n,L,mode,price,out};
}
module.exports={runtime,local52,direct52};
