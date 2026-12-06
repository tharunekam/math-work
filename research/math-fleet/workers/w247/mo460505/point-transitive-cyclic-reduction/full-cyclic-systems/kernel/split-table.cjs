#!/usr/bin/env node
'use strict';
const fs=require('node:fs');
const src=fs.readFileSync(process.argv[2],'utf8'), out=process.argv[3];
const start=src.indexOf('theorem checkedOperation');
if(start<0) throw Error('operation theorem not found');
const ns='W247.CyclicFull';
function emit(name,text){fs.writeFileSync(out+'/'+name+'.lean',text);}
emit('CyclicTableData',src.slice(0,start)+'\nend '+ns+'\n');
const jobs=['CyclicTableData'], parts=[], entries=[['goodRow','checkedOperation'],['goodTranslate','checkedClosedTranslates'],['translateSeparated','checkedTranslateSeparation']];
for(let i=0;i<133;i++) {
  const name='CyclicPoint'+String(i).padStart(3,'0');
  let text='prelude\nimport CyclicTableData\nset_option Elab.async false\nset_option maxHeartbeats 10000000\nset_option maxRecDepth 30000\nnamespace '+ns+'\n';
  for(const [f] of entries) text+='theorem '+f+'At'+i+' : '+f+' '+i+' = true := by decide +kernel\n';
  emit(name,text+'end '+ns+'\n'); parts.push(name); jobs.push(name);
}
const coordinates=Array.from({length:133},(_,i)=>i);
let text='prelude\n'+parts.map(n=>'import '+n).join('\n')+'\nset_option Elab.async false\nset_option maxHeartbeats 15000000\nset_option maxRecDepth 40000\nnamespace '+ns+'\n';
for(const [f,n] of entries) {
  text+='theorem '+n+' : allPoints.all '+f+' = true := by\n';
  text+='  change ['+coordinates.join(',')+'].all '+f+' = true\n';
  text+='  simp ['+coordinates.map(i=>f+'At'+i).join(', ')+']\n';
}
for(const [_,n] of entries) text+='#print axioms '+n+'\n';
emit('CyclicFull',text+'end '+ns+'\n');
jobs.push('CyclicFull','MultiplierCover','Multiplier11','Multiplier30');
fs.writeFileSync(out+'/modules.txt',jobs.join('\n')+'\n');
