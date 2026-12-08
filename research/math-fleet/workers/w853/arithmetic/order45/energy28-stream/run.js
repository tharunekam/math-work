'use strict';
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const json=s=>JSON.parse(fs.readFileSync(path.join(__dirname,s),'utf8')),text=s=>fs.readFileSync(path.join(__dirname,s),'utf8');
function moduleOf(s){const m={exports:{}};new Function('module','require',s)(m,{main:null});return m.exports;}
function makeModel(stock,inputs,b,L,fast){const source=text('kernel/graph.js'),needle='[[10,5,7,8,5,10],[14,2,6,7,2,14]',visitor="const cb=f=>{const key=f.join(',');";
 assert.equal(source.split(needle).length,2);assert.equal(stock['graph49.js'].split(visitor).length,2);
 const raw=fast?require('./kernel/fast').apply(stock,text('kernel/four-block.js')):stock;
 const G=moduleOf(source).instantiate(b,raw,inputs,L),G4=moduleOf(source.replace(needle,'[[17,5,6,17],[14,2,6,7,2,14]')).instantiate(b,raw,inputs,L);
 const r={...raw,'graph49.js':raw['graph49.js'].replace(visitor,"const cb=f=>{if(globalThis.W853OriginalLeaf(f))return;const key=f.join(',');")};
 return{G,G4,stream:moduleOf(source).instantiate(b,r,inputs,L)};}
function detector(n,L,make,limit){
 const floor=Number(BigInt(L)*1000000000n/(256n*BigInt(n)**2n)),tables=[],supports=[],counts=[],minimum=[],radius=Math.floor(Math.sqrt(L));let occurrences=0;
 function add(w){const P=make(w),t=new Float64Array(n*n);assert(Number.isSafeInteger(P.base));let bound=BigInt(Math.abs(P.base));
 for(let d=1;d<n;d++){let largest=0;for(let j=Math.max(1,d-radius);j<=Math.min(n-1,d+radius);j++){const x=P.cost[d][j];assert(Number.isSafeInteger(x));t[d*n+j]=x;largest=Math.max(largest,Math.abs(x));}bound+=BigInt(largest);}
 assert(bound<=9007199254740991n);tables.push([P.base,t]);supports.push(w.slice());counts.push(0);minimum.push(null);}
 function test(w){occurrences++;const moves=[];for(let i=1;i<n;i++)if(w[i]!==i){assert(Math.abs(w[i]-i)<=radius);moves.push(i*n+w[i]);}
 function pass(k){const [base,t]=tables[k];let a=base;for(const v of moves)a+=t[v];if(a<=floor)return false;counts[k]++;minimum[k]=minimum[k]===null?a:Math.min(minimum[k],a);return true;}
 for(let i=0;i<tables.length;i++)if(pass(i))return true;
 if(tables.length<limit){add(w);if(pass(tables.length-1))return true;}return false;}
 return{test,summary:()=>({occurrences,supports,counts,minimum})};}
function run(L,start,end,opts={}){
 const stock=require('./kernel/original/input').raw(),b=require('./kernel/original/order45').open(stock),bundle={d:json('inputs/d.json'),low:json('inputs/low.json'),p:Object.fromEntries(['row','lag','gram'].map(k=>[k,json('inputs/'+k+'.json')]))};
 if(opts.full){assert.deepEqual(b.prerequisites(),json('high/prerequisites.json'));assert.deepEqual(b.inputs(),bundle);}
 const model=makeModel(stock,bundle,b,L,!opts.ordinary),stockG=model.G,s=stockG.scalar();assert.equal(s.L,L);assert.equal(s.n,45);assert(Number.isInteger(start)&&Number.isInteger(end)&&start>=0&&start<end&&end<=s.cuts.length);
 const all=json('references.json'),picked=Array.from({length:80},(_,i)=>all[Math.floor(i*(all.length-1)/79)]);assert.equal(all.length,264);
 const base=stockG.standard(JSON.parse(stock['old-lists.json'])).concat(picked.map(([w,j])=>stockG.at(w,j))),out=[];
 for(let i=start;i<end;i++){const d=detector(45,L,w=>model.G4.at(w,0),opts.limit??3000);assert(!globalThis.W853OriginalLeaf);globalThis.W853OriginalLeaf=d.test;let h;
 try{h=model.stream.search({...s,cuts:[s.cuts[i]]},base,100000);}finally{delete globalThis.W853OriginalLeaf;}
 const r=d.summary(),covered=r.counts.reduce((x,y)=>x+y,0);assert.equal(covered+h.words.length,r.occurrences);assert.equal(h.stats.reduce((x,v)=>x+v.leaves,0),r.occurrences);
 out.push({i,range:s.cuts[i].slice(0,2),stats:h.stats,occurrences:r.occurrences,trained:r.supports,minimum:r.minimum,counts:r.counts,remaining:h.words});}
 return {n:45,L,start,end,out};}
module.exports={makeModel,detector,run};
if(require.main===module){const args=process.argv.slice(2),[L,start,end]=args.slice(0,3).map(Number);console.log(JSON.stringify(run(L,start,end,{full:args.includes('--full-inputs'),ordinary:args.includes('--ordinary')})));}