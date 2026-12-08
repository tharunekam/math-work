'use strict';
function lowerModelCover(bank,atlas,gramAlgebra,gradeEliminants,field){
 const groups=new Map(bank.map(w=>[w.word,[]])),pairs=[];for(let i=0;i<7;i++)for(let j=i+1;j<7;j++)pairs.push([i,j]);
 function perms(prefix,available,visit){if(!available.length){visit(prefix);return;}for(const a of available)perms([...prefix,a],available.filter(x=>x!==a),visit);}
 for(const model of atlas.models){
   const F=field(model.conductor),pins=model.coordinates.map(p=>p.map(F.parse)),W=Array.from({length:7},()=>Array(7).fill(-1)),color=[];
   for(const [k,[i,j]]of pairs.entries()){const h=model.edgeColors[k],d=pins[i].map((x,s)=>F.sub(x,pins[j][s])),v=F.add(F.mul(d[0],d[0]),F.mul(d[1],d[1]));W[i][j]=W[j][i]=h;
     if(v.key===F.zero.key||color[h]&&color[h].key!==v.key)throw Error('incorrect physical model');color[h]=v;}
   if(color.length!==model.oldHues||new Set(color.map(q=>q.key)).size!==model.oldHues)throw Error('old hues merged');
   const seen=new Set();perms([],[0,1,2,3,4,5,6],p=>{
    const names=[],digits=[];for(const [i,j]of pairs){const h=W[p[i]][p[j]];if(!names.includes(h))names.push(h);digits.push(names.indexOf(h));}
    const w=digits.join('');if(!groups.has(w))return;const tag=w+'|'+names.join();if(seen.has(tag))return;seen.add(tag);
    const unit=F.inverse(color[names[0]]),coef=names.slice(1).map(h=>F.mul(color[h],unit)),intervals=coef.map(x=>F.initial.enclose(x));
    groups.get(w).push({id:model.id,permutation:p,normalized:coef.map(c=>c.key),intervals,scale:F.initial.S});
   });if(!seen.size)throw Error('model outside word bank: '+model.id);
 }
 const result=[];for(const h of bank){const algebra=gramAlgebra(h.word);let e=algebra.eliminants(),degree=3;for(;e.some(v=>!v)&&degree<=6;){algebra.close(degree);e=algebra.eliminants();if(e.some(v=>!v))degree++;}if(e.some(v=>!v))throw Error('no lower eliminants');
   const grade=gradeEliminants(h.word,e,()=>({nodes:0,stars:0,cappedFormalLeaves:0}),h.source_index),cover=grade.boxes.map(()=>[]),scale=1n<<256n,physical=groups.get(h.word);
   for(const m of physical){const matches=[];for(const [k,b]of grade.boxes.entries()){if(b.selected.every((r,j)=>{const [l,u]=r.interval.map(BigInt),[a,d]=m.intervals[j];return l*m.scale<=d*scale&&u*m.scale>=a*scale;}))matches.push(k);}
     if(matches.length!==1)throw Error('model matches '+matches.length+' spectra at '+h.source_index);
     const ids=cover[matches[0]];if(!ids.some(q=>q.model===m.id))ids.push({model:m.id,permutation:m.permutation,normalized:m.normalized});}
   if(cover.some(v=>!v.length))throw Error('uncovered lower physical spectrum '+h.source_index);
   result.push({sourceIndex:h.source_index,word:h.word,degree,eliminants:e,tuples:grade.tuples,spectra:cover});
 }
 return result;
}
module.exports=lowerModelCover;
if(require.main===module){const fs=require('node:fs'),path=require('node:path'),read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8'));
const run=lowerModelCover(read('seven-anchor-word-banks.json').seven,read('seven-lower-cyclotomic-anchors.json'),require('./seven-rigid-gram-eliminants.js'),require('./seven-rigid-gram-root-grades.js'),require('./seven-real-radical-field.js'));console.log(JSON.stringify(run));}
