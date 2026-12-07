'use strict';
const fs=require('node:fs'),path=require('node:path'),zlib=require('node:zlib');
const code=fs.readFileSync(path.join(__dirname,'ordinary.js'),'utf8');
const {layer,fromWord,toWord}=new Function(code+';return {layer,fromWord,toWord}')();
let parents=[fromWord(4,'1110')];const trace=[];
for(const [n,levels] of [[5,[7]],[6,[13,14]],[7,[22,23]],[8,[35,36]],[9,[52,53,54]]]){if(n===7&&layer(parents,24).roster.length)throw Error('order-seven upper');const next=[];for(const e of levels){const x=layer(parents,e);trace.push([n,e,x.parents,x.nodes,x.labels,x.roster.length]);next.push(...x.roster);}parents=next;}
if(layer(parents,76).roster.length)throw Error('order-ten upper');
const totals={};for(const e of [73,74,75]){const S=new Set;for(let s=0;s<parents.length;s+=30){for(const p of layer(parents.slice(s,s+30),e).roster)S.add(toWord(10,p.edges));}
const got=[...S].sort().join('\n')+'\n',saved=zlib.gunzipSync(fs.readFileSync(path.join(__dirname,'E'+e+'.txt.gz'))).toString('utf8');if(got!==saved)throw Error('roster mismatch for '+e);totals[e]=S.size;}
console.log(JSON.stringify({trace,totals}));