'use strict';
const fs=require('node:fs'),path=require('node:path'),a=require('node:assert/strict');
const j=k=>JSON.parse(fs.readFileSync(path.join(__dirname,k),'utf8'));
const dirs=(k,tag)=>fs.readdirSync(path.join(__dirname,k)).filter(x=>x.startsWith(tag)).sort();
const Gmod=require('./kernel/graph'),A=require('./apply-one');
function verify(argv){
 const L=26,n=45,full=argv.includes('--full-inputs'),get=k=>{const i=argv.indexOf(k);return i<0?null:argv[i+1];};
 const phase=get('--phase')||'all',shard=get('--chunk');a(['all','inputs','graph','prior','transfer','terminal'].includes(phase));
 const raw=require('./kernel/original/input').raw(),b=require('./kernel/original/order45').open(raw);
 const bundle={d:j('inputs/d.json'),low:j('inputs/low.json'),p:Object.fromEntries(['row','lag','gram'].map(k=>[k,j('inputs/'+k+'.json')]))};
 if(full||phase==='inputs'){a.deepEqual(b.prerequisites(),j('high/prerequisites.json'));a.deepEqual(b.inputs(),bundle);}
 const G=Gmod.instantiate(b,raw,bundle,L),r0=j('donor-462.json'),r1=j('donor-291.json'),references=[...r0,...r1],memo=new Map();
 a.equal(r0.length,462);a.equal(r1.length,291);
 function plane(ix){a(Number.isSafeInteger(ix)&&ix>=0&&ix<references.length);if(!memo.has(ix)){const [f,g]=references[ix];a(g>=0&&g<4);memo.set(ix,G.at(f,g));}return memo.get(ix);}
 const base=j('graph/count.json'),names=dirs('graph','chunk-');a.deepEqual(base,{L,n,words:88948,chunk:2400});a.equal(names.length,38);
 if(phase==='all'||phase==='graph'){
 const s=G.scalar();a.deepEqual(s,j('scalar.json'));const chosen=j('selection.json'),as=G.standard(JSON.parse(raw['old-lists.json']));a.equal(chosen.length,72);for(const ix of chosen)as.push(plane(ix));
 const graph=G.search(s,as,100000);a.deepEqual(graph.stats,j('graph/stats.json'));a.equal(graph.words.length,base.words);a.equal(new Set(graph.words.map(f=>f.join(','))).size,base.words);
 for(let k=0;k<names.length;k++)a.deepEqual(graph.words.slice(2400*k,2400*k+2400),j('graph/'+names[k]+'/words.json'));
 }
 const keep=(k)=>phase==='all'||shard===null||k===shard;
 let minimum=Infinity;function check(p,words,live,removed,v){const x=A.applyOne(n,L,p,words,live);a.equal(x.count,removed);a(removed>0&&Number.isSafeInteger(v));a.equal(x.minimum,v);a(BigInt(v)*256n*45n**2n>BigInt(L)*1000000000n);minimum=Math.min(minimum,v);return x.next;}
 function pass(words,rows,base){let live=words.map((_,i)=>i),last=-1;for(const [ix,count,low]of rows){a(ix>last&&ix>=0&&ix<(base?291:462));last=ix;live=check(plane(ix+base),words,live,count,low);}return live;}
 const small=[],finalWords=[];
 for(const k of names){
 const words=j('graph/'+k+'/words.json'),r=j('prior/'+k+'/result.json');a.equal(r.words,words.length);a.equal(r.survivors,r.next.length);
 if((phase==='all'||phase==='prior')&&keep(k))a.deepEqual(pass(words,r.rows,0),r.next);
 for(const ix of r.next)small.push(words[ix]);}
 a.equal(small.length,9391);
 const transfers=dirs('transfer','chunk-');a.equal(transfers.length,8);
 for(let i=0;i<transfers.length;i++){const k=transfers[i],words=small.slice(i*1200,(i+1)*1200),r=j('transfer/'+k+'/record.json');a.equal(r.total,words.length);
 if((phase==='all'||phase==='transfer')&&keep(k))a.deepEqual(pass(words,r.steps,462),r.next);
 for(const ix of r.next)finalWords.push(words[ix]);}
 a.equal(finalWords.length,1720);const groups=dirs('terminal','shard-');a.equal(groups.length,8);
 let fresh=0;for(const [k,name]of groups.entries()){const words=finalWords.filter((_,i)=>i%8===k),r=j('terminal/'+name+'/ledger.json');a.equal(r.next.length,0);a.equal(r.unresolved,false);fresh+=r.steps.length;
 if((phase==='all'||phase==='terminal')&&keep(name)){a.deepEqual(words,j('residual/'+name+'/words.json'));let live=words.map((_,i)=>i);for(const [ix,part,removed,low]of r.steps){a.equal(ix,live[0]);a(Number.isInteger(part)&&part>=0&&part<4);live=check(G.at(words[ix],part),words,live,removed,low);}a.deepEqual(live,[]);}}
 if(phase!=='all')return {n,L,phase,shard,passed:true};
 const population=require('./kernel/original/prefix-area-counts').counts(44,L)[L],result={n,L,population,covered:true,terminal:88948,after462:9391,after753:1720,shards:8,fresh,minimum};a.deepEqual(result,j('result.json'));return result;}
 module.exports={verify};if(require.main===module)console.log(JSON.stringify(verify(process.argv.slice(2))));