'use strict';
const {rankThreeObservers}=require('./five-circular-eight-three-observers.js');
const {charFiber}=require('./five-circular-eight-three-character-fibers.js');
function gradeRankThree(rows){const K=rankThreeObservers(),groups=new Map();if(rows.length!==1568)throw Error('incomplete observer universe');
 for(let i=0;i<rows.length;i++){const z=rows[i];if(String(z.word)!==String(K.records[i])||z.wild||z.remainder?.length)throw Error('unresolved or reordered observer word');for(const id of z.characters||[]){const key=id.join();if(!groups.has(key))groups.set(key,[]);groups.get(key).push(i);}}
 const fibers=[];for(const [key,ids] of groups){if(ids.length<4)continue;const character=key.split(',').map(Number),B=charFiber(K,character),grade=ids.map(i=>({id:i,...B.projected(rows[i].word)}));if(grade.some(r=>r.wild||r.mask?.length))throw Error('additional incidence masks require a concurrence calculation');fibers.push({character,grade,wild:[],atoms:[]});}
 return {records:rows.length,totalCharacters:groups.size,threshold:4,fibers};}
module.exports={gradeRankThree};
if(require.main===module){const rows=[];for(let j=0;j<1568;j+=56)rows.push(...require('./five-circular-eight-three-characters/records-'+String(j).padStart(4,'0')+'.json'));console.log(JSON.stringify(gradeRankThree(rows)));}