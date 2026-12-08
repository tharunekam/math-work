'use strict';
const fs=require('node:fs'),path=require('node:path'),read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8'));
const families=read('seven-five-family-conics.json'),original=read('seven-five-conic-stars.json'),expected=read('complete-conic-spoke-coverage.json');
const stars=require('./seven-five-conic-stars.js'),records=families.map(f=>{
 const rows=stars(f,false,true).stars,old=original.find(r=>r.idx===f.idx&&!r.vertical).stars,bank=new Set(old.map(x=>JSON.stringify(x)));
 if(rows.some(r=>!bank.has(JSON.stringify(r))))throw Error('uncovered unrestricted star at '+f.idx);
 return {idx:f.idx,old:old.length,complete:rows.length,removed:old.length-rows.length,highFresh:rows.filter(r=>[...r.word].filter(c=>c==='5').length>4).length};
});
if(JSON.stringify(records)!==JSON.stringify(expected))throw Error('independent all-mode census changed');
console.log(JSON.stringify({families:records.length,unrestricted:records.reduce((a,b)=>a+b.complete,0),containedIn:records.reduce((a,b)=>a+b.old,0)}));
