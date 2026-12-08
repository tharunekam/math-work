'use strict';
const fs=require('node:fs'),path=require('node:path'),a=require('node:assert/strict'),j=k=>JSON.parse(fs.readFileSync(path.join(__dirname,k),'utf8'));
const goal=1193565691963n,positive=v=>Number.isSafeInteger(v)&&BigInt(v)*100000n>goal;
function run(argv){
 const {M,L,planes,cond,n,scale,b,raw,inputs}=require('./model').model(argv.includes('--full-inputs')),population=require('./population').counts(44,L)[L],choose=j('selection.json'),refs=[...j('donor-462.json'),...j('donor-291.json')],graphCore=require('./finite/graph').instantiate(b,raw,inputs,L),gm=require('./graph'),pr=require('./planning'),pay=require('./apply-one'),memo=new Map();
 a.equal(planes.population,population);a.equal(refs.length,753);a.equal(choose.length,72);
 function get(i){a(Number.isSafeInteger(i)&&i>=0&&i<refs.length);if(!memo.has(i))memo.set(i,graphCore.at(...refs[i]));return memo.get(i);}
 const G=gm.prepare(fs.readFileSync(path.join(__dirname,'conditional/energy-dag.js'),'utf8'),n,scale,45,L,[],choose.map(get));
 a.equal(G.population,population);const fine=j('fine.json'),groups=fs.readdirSync(path.join(__dirname,'mixed')).filter(k=>k.startsWith('group-')).sort();
 a.equal(fine.length+groups.length,M.entries.length);a.equal(M.max,727401);let cursor=0,rawCells=0,visits=0,terminal=0,minimum=Infinity,fresh=0,subcells=0;
 function tick(a0,b0){a.equal(a0,cursor);a(b0>a0);cursor=b0;subcells++;}
 for(const [i,r]of fine.entries()){const source=M.entries[i],coarse=M.eval(source.row),cells=coarse[4]?[coarse]:source.cuts.map(k=>M.eval(k));a.equal(r.i,i);a.deepEqual(cells,r.cells);for(const [a0,b0,v,,ok]of cells){a(ok&&positive(v));minimum=Math.min(minimum,v);tick(a0,b0);}}
 for(const [k,name]of groups.entries()){
 const prefix='mixed/'+name+'/',r=j(prefix+'original/row.json'),paylog=j(prefix+'result.json'),i=k+fine.length,c=M.eval(M.entries[i].row);a.equal(r.i,i);a.equal(r.L,L);a.deepEqual(c,r.coarse);a.equal(r.tests.length,r.observed.length);
 if(c[4]){a(positive(c[2]));minimum=Math.min(minimum,c[2]);tick(c[0],c[1]);a.equal(r.tests.length,0);}
 else a.equal(r.coarse[0],cursor);
 const words=[],seen=new Set();for(let j0=0;j0<r.tests.length;j0++){
   const t=r.tests[j0],s=pr.survey(M,cond,planes,t.lo,t.hi,{step:100000,ceiling:2150000});a.deepEqual(s,t);tick(t.lo,t.hi);a.equal(s.empty,s.rlo>s.rhi);
   let upper=s.rhi;for(const z of s.tests){a.equal(z.y,upper);a(z.x<=z.y);if(!z.pass){a.equal(s.cap,upper);break;}a(positive(z.price));minimum=Math.min(minimum,z.price);rawCells++;upper=z.x;}
   if(!s.empty&&s.cap===null)a.equal(upper,s.rlo);
   const g=s.cap===null?{complete:true,live:0,visits:0,words:[]}:G.search({lo:s.lo,hi:s.hi,rHi:s.cap},{maxVisits:3000000,maxWords:30000});
   a(g.complete);a.deepEqual(g,r.observed[j0]);a.equal(g.live,g.words.length);visits+=g.visits;
   for(const f of g.words){const key=f.join(',');if(!seen.has(key)){seen.add(key);words.push(f);}}
 }a.equal(cursor,c[1]);a.equal(paylog.total,words.length);terminal+=words.length;let live=words.map((_,i)=>i);
 function apply(p,count,price){const z=pay.applyOne(45,L,p,words,live);a.equal(z.count,count);a.equal(z.minimum,price);a(BigInt(price)*256n*2025n>BigInt(L)*1000000000n);live=z.next;}
 let previous=-1;for(const [idx,count,price]of paylog.used){a(idx>previous&&idx<refs.length);previous=idx;apply(get(idx),count,price);}a.deepEqual(live,paylog.next);
 for(const [idx,part,removed,price]of j(prefix+'terminal.json')){a.equal(idx,live[0]);a(Number.isInteger(part)&&part>=0&&part<4);apply(graphCore.at(words[idx],part),removed,price);fresh++;}
 a.equal(live.length,0);}
 a.equal(cursor,M.max);const result={n:45,L,population,covered:true,varianceCells:subcells,rawCells,visits,terminal,fresh,minimum,varianceEnd:cursor};a.deepEqual(result,j('result.json'));return result;
}
module.exports={run};if(require.main===module)console.log(JSON.stringify(run(process.argv.slice(2))));
