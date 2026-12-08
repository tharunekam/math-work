'use strict';
const generic=require('./seven-five-generic-conic-closure.js');
function audit(f,v){
 const rows=[];const result=generic(f,v,r=>rows.push(r));const known=v.stars.filter(w=>w.p===null);
 if(known.length!==rows.length||new Set(rows.map(w=>w.word)).size!==known.length)throw Error('incomplete generic rows');
 const positions=rows.filter(r=>r.status==='measured-candidate'||r.status==='old-candidate');
 if(positions.length!==result.viableGenericStars)throw Error('generic point count');
 const maximum=result.allOld+Math.max(0,...result.diameterGroups);
 if(maximum>3)throw Error('four compatible generic extra sites');
 return {idx:f.idx,maximum,statuses:Object.fromEntries([...new Set(rows.map(q=>q.status))].map(s=>[s,rows.filter(v=>v.status===s).length])),
   diameterGroups:result.diameterGroups,rows};
}
module.exports=audit;
if(require.main===module){
 const fs=require('node:fs'),path=require('node:path'),read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8')),
   Fs=read('seven-five-family-conics.json'),values=read('seven-five-conic-stars.json');
 const out=Fs.map(f=>audit(f,values.find(v=>v.idx===f.idx)));
 console.log(JSON.stringify(process.argv.includes('--full')?out:out.map(({rows,...v})=>v),(_,v)=>typeof v==='bigint'?String(v):v));
}

