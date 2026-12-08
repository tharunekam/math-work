'use strict';
const {pg,modp}=require('./six-higher-eight-pin-curve-sieve.js');
const {gcdZ,divZ}=require('./six-higher-model-nine-projection.js');
const {isolates}=require('./six-higher-model-nine-real-census.js');
const prime=65521,trim=p=>{while(p.length&&!p.at(-1))p.pop();return p;};
function splitWords(rows){const parts=[];
 const red=p=>trim(p.map(v=>modp(Number(v%BigInt(prime)))));for(const r of rows)for(const f of r.cosinePolynomials||[]){const word=r.word.join();let p=f.map(BigInt),pm=red(p);for(let i=0,n=parts.length;i<n&&p.length>1;i++){
 const part=parts[i],q=part.poly;if((pm.length===p.length||part.mod.length===q.length)&&pg(pm,part.mod).length===1)continue;const g=gcdZ(q,p);if(g.length<=1)continue;const t=divZ(q,g);if(t.length>1){part.poly=t;part.mod=red(t);parts.push({poly:g,mod:red(g),words:new Set([...part.words,word])});}else part.words.add(word);p=divZ(p,g);pm=red(p);}
 if(p.length>1)parts.push({poly:p,mod:pm,words:new Set([word])});}
 return parts.map(q=>({poly:q.poly.map(String),words:[...q.words].map(w=>w.split(',').map(Number))}));}
function fourWords(rows){return splitWords(rows).filter(q=>q.words.length>=4).map(q=>({...q,realRoots:isolates(q.poly.map(BigInt)).map(r=>r.map(String))})).filter(q=>q.realRoots.length);}
module.exports={splitWords,fourWords};
if(require.main===module){const rows=[];for(let i=0;i<8;i++)for(let j=i+1;j<8;j++)rows.push(...require('./six-higher-model-one-step/pair-'+i+'-'+j+'.json'));console.log(JSON.stringify(fourWords(rows)));}
