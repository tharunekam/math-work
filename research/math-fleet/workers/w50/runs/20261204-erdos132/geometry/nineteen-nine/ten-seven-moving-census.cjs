'use strict';
const {anchor}=require('./moving-spectrum-slices.cjs');
const {movingObserver,dataFromFiles}=require('./moving-octad-observers.cjs');
const {joinGeneric}=require('./moving-octad-generic-pairs.cjs');
const {uniqueObservers}=require('./unique-seven-diameter-observers.cjs');
const {joinThree}=require('./unique-seven-generic-triples.cjs');
const {octadFilter}=require('./ten-singleton-octad-filter.cjs');
const {solve}=require('./ten-core-seven-to-nineteen-nine.cjs');
const pentagons='001223341102324311324230342320556646563653522';
function singletonInTen(word){
 const v=Array.from(word,Number),counts=Array(7).fill(0),degrees=Array.from({length:10},()=>Array(7).fill(0)),edges=Array.from({length:10},()=>Array(10).fill(-1));let k=0;
 for(let i=0;i<10;i++)for(let j=i+1;j<10;j++){const c=v[k++];edges[i][j]=c;counts[c]++;degrees[i][c]++;degrees[j][c]++;}
 for(let i=0;i<10;i++)for(let j=i+1;j<10;j++)for(let c=0;c<7;c++)if(counts[c]-degrees[i][c]-degrees[j][c]+(edges[i][j]===c?1:0)===1)return {omitted:[i,j],color:c};
 return null;
}
function archive(patterns,read){
 const census=read('seven-core-seven-census.json'),{small,octads,words}=dataFromFiles(patterns,census,read('seven-core-exchange-eight.json'));
 function one(sector,id){
  if(sector==='singleton'){const r=movingObserver(words[id],small,octads);r.joint=joinGeneric(r,small,words);return {index:id,...r};}
  if(sector==='unique'){if(!census.open.includes(id))throw Error('unknown retained seven-site index');const r=uniqueObservers(patterns[id],small,octads);r.joint=joinThree(r,small);return r;}
  throw Error('specify singleton or unique');
 }
 function audit(){
  const sources={sevenfold:new Set(),singleton:new Set(),unique:new Set()},emptyStats=()=>({records:0,spectra:0,fieldFactors:0,genericProfiles:0,rawTenWords:0,unresolved:[]}),summary={sevenfold:{rows:0,fields:0,triples:0,passed:0},singleton:emptyStats(),unique:emptyStats()};
  for(let i=0;i<patterns.length;i+=250){const s=read('seven-core-sevenfold-'+i+'.json');summary.sevenfold.rows+=s.templates;for(const k of ['fields','triples','passed'])summary.sevenfold[k]+=s[k];for(const w of s.words)sources.sevenfold.add(w);}
  function absorb(r,sector,id){const a=summary[sector],words=sources[sector];a.records++;a.spectra+=r.finite.length;a.genericProfiles+=r.generic.length;
   if(r.unprocessed?.length)a.unresolved.push([id,'unprocessed-spoke-prefix',r.unprocessed]);
   for(const f of r.finite)for(const g of f.grades){a.fieldFactors++;if(g.open)a.unresolved.push([id,g.open]);else if(!g.empty&&!Array.isArray(g.words))throw Error('ungraded finite factor');for(const w of g.words||[]){a.rawTenWords++;words.add(w);}}
   const join=r.joint||(sector==='unique'?joinThree(r,small):null);if(!join)throw Error('missing generic join');for(const w of join.words){a.rawTenWords++;words.add(w);}
  }
  for(let i=0;i<words.length;i+=2){const block=read('moving-singleton-octads-'+i+'.json');if(block.length!==Math.min(2,words.length-i))throw Error('incomplete singleton block');for(let j=0;j<block.length;j++){if(block[j].index!==i+j||block[j].word!==words[i+j]||block[j].first!==0||block[j].last!==7)throw Error('incomplete or misindexed singleton record');const state=anchor(words[i+j]);if(state.q!==7||state.cell.source!==block[j].base[0]||state.cell.target!==block[j].base[1])throw Error('incorrect singleton anchor at '+(i+j));absorb(block[j],'singleton',i+j);}}
  for(const id of census.open){const r=read('seven-unique-diameter-'+id+'.json');if(r.word!==patterns[id].join('')||r.lo!==0||r.hi!==21)throw Error('incomplete or misindexed unique record');if(r.base){const state=anchor(patterns[id],7);if(state.q!==7||state.cell.coeff.length!==7||state.cell.source!==r.base[0]||state.cell.target!==r.base[1])throw Error('incorrect seven-label anchor at '+id);}absorb(r,'unique',id);}
  const accept=octadFilter(words),physical=[];for(const w of [...new Set([...sources.sevenfold,...sources.singleton,...sources.unique])].sort()){
   const from=Object.keys(sources).filter(k=>sources[k].has(w));let grade;
   if(from.length===1&&from[0]==='unique'&&singletonInTen(w))grade={excluded:'already closed singleton-octad sector',witness:singletonInTen(w)};
   else if(w===pentagons)grade={twoFreshPentagons:'ae01489fe66424eab9f59002aacb66359fc28814'};
   else if(!from.includes('sevenfold')&&!accept(Array.from(w,Number)))grade={excluded:'singleton octad outside retained catalogue'};
   else grade=solve(w,true);physical.push({word:w,from,grade});
  }return {summary,distinct:Object.fromEntries(Object.entries(sources).map(([k,v])=>[k,v.size])),physical};
 }
 return {one,audit};
}
module.exports={archive,singletonInTen};
if(require.main===module){const fs=require('node:fs'),path=require('node:path'),[catalog,sector,id]=process.argv.slice(2),P=JSON.parse(fs.readFileSync(catalog,'utf8')).patterns,read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8')),run=archive(P,read);console.log(JSON.stringify(sector==='audit'?run.audit():run.one(sector,+id)));}
