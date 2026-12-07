"use strict";
// Execute the original complete 52 setup, the corrected scalar proof, and the nine prior exhaustive graph trees.
const fs=require('node:fs'),path=require('node:path');
const dir=__dirname,base=process.env.W853_ASYMPTOTIC_BASE||path.dirname(dir),here=path.join(base,'finite-energy-52');
const packed={};for(const k of fs.readdirSync(dir)){if(k.endsWith('.json')||k.endsWith('.gz.b64')||k.endsWith('.js'))packed[k]=fs.readFileSync(path.join(dir,k),'utf8');}
const pure=require('./packed-replay'),read=k=>k in packed?packed[k]:pure.inflate(packed[k+'.gz.b64']);
const rec=pure.verify(packed);const expected=JSON.parse(read('expected-continuation.json'));
const original=read('original-entry.js'),start=original.indexOf(' const energies=[];'),end=original.indexOf('\n}finally',start);
if(start<0||end<0)throw Error('original cold entry anchor');
function install(root){for(const k of ['old-small-boxes.json','historical-graphs.json','replay-prior-graph.js'])fs.writeFileSync(path.join(root,k),read(k));}
const verify=" assert.deepEqual(reflected,expected.reflection);assert.deepEqual(cap,expected.capacity);install(root);const independent=[];for(const L of [50,52,54,56,58,60,62,64,66])independent.push(js('replay-prior-graph.js',L));console.log(JSON.stringify({n:52,energies:rec,priorEnumerations:independent,continuous:reflected.interval,staticFrom:cap.staticFrom}));";
new Function('require','__dirname','process','rec','expected','install',original.slice(0,start)+verify+original.slice(end))(require,here,process,rec,expected,install);
