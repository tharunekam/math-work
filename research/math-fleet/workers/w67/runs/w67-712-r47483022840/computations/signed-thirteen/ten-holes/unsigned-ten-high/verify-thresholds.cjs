'use strict';
const fs=require('node:fs'),z=require('node:zlib'),path=require('node:path');
const read=n=>fs.readFileSync(path.join(__dirname,n));
const admissible=new Function(read('ordinary.js').toString()+';return (w,H)=>maybe(10,fromWord(10,w).edges,H)')();
const records=[];for(const [e,H] of [[73,6],[74,8],[75,8]]){const all=z.gunzipSync(read('E'+e+'.txt.gz')).toString().trim().split(/\s+/),got=all.filter(w=>admissible(w,H)),expected=read('threshold-'+e+'.txt').toString().trim().split(/\s+/).sort();if(got.join('\n')!==expected.join('\n'))throw Error('threshold roster mismatch');records.push({E:e,H,parents:all.length,feasible:got.length,missing:0,excess:0});}
console.log(JSON.stringify(records));