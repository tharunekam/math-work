'use strict';
const fs=require('node:fs'),p=require('node:path'),assert=require('node:assert/strict');
const json=k=>JSON.parse(fs.readFileSync(p.join(__dirname,k),'utf8'));
function certify(raw,b,d,words){
  const archive=JSON.parse(raw['kernel/inputs/prior/graph-sources-and-inputs.json']);
  const names=Object.keys(archive).filter(k=>k.endsWith('/four-block-certificate.js'));assert.equal(names.length,1);
  const stock={exports:{}};new Function('module',archive[names[0]])(stock);
  const g=stock.exports,records=b.eng.assemble(45,b.A,d).data['../../arithmetic/natural-normalized-21-169.json'].rows.filter(r=>r.order===45);assert.equal(records.length,1);const natural=records[0].permanent;
  assert.equal(natural,'818918829096516697815324218466956649233030524960331917517605226402885081847979202133974973164233344499580928');
  let minimum=Infinity;for(const f of words){assert.equal(f.length,45);assert.equal(f[0],0);assert.equal(new Set(f).size,45);assert(f.every(x=>Number.isInteger(x)&&x>=0&&x<45));assert.equal(f.reduce((v,x,i)=>v+(x-i)**2,0),26);
    const t=g.certify(f,g.columnWeights(f),[17,5,6,17],natural);assert.equal(t.status,'strict');assert.equal(t.squaredDisplacement,'26');const v=Number(t.lowerBillionths);assert(Number.isSafeInteger(v)&&v>=1000000000);minimum=Math.min(minimum,v);}
  return minimum;
}
function run(argv){
  const raw=require('./kernel/original/input').raw(),b=require('./kernel/original/order45').open(raw),bundle={d:json('inputs/d.json'),low:json('inputs/low.json'),p:Object.fromEntries(['row','lag','gram'].map(k=>[k,json('inputs/'+k+'.json')]))};
  if(argv.includes('--full-inputs')){assert.deepEqual(b.prerequisites(),json('high/prerequisites.json'));assert.deepEqual(b.inputs(),bundle);}
  const n=45,L=26,mode=argv.includes('--direct-only')?'direct':'all',A=require('./apply-one'),G=require('./kernel/graph').instantiate(b,raw,bundle,L),refs0=json('donor-462.json'),refs1=json('donor-291.json'),refs=[...refs0,...refs1],memo=new Map();
  assert.equal(refs0.length,462);assert.equal(refs1.length,291);
  function plane(i){assert(Number.isSafeInteger(i)&&i>=0&&i<refs.length);if(!memo.has(i))memo.set(i,G.at(...refs[i]));return memo.get(i);}
  function folders(k){return fs.readdirSync(p.join(__dirname,k)).filter(s=>s.startsWith('chunk-')).sort();}
  function remaining(words,steps,offset){let live=words.map((_,i)=>i),last=-1;for(const [i,removed,low]of steps){assert(i>last&&i<(offset===0?462:291));last=i;const z=A.applyOne(n,L,plane(offset+i),words,live);assert.equal(z.count,removed);assert.equal(z.minimum,low);assert(removed>0&&BigInt(low)*256n*2025n>26000000000n);live=z.next;}return live;}
  const corpus=[];for(let k=0;k<8;k++)corpus.push(...json('residual/shard-0'+k+'/words.json'));assert.equal(corpus.length,1720);
  if(mode==='all'){
    const scalar=G.scalar();assert.deepEqual(scalar,json('scalar.json'));const refs=json('selection.json');assert.equal(refs.length,72);
    const graph=G.search(scalar,G.standard(JSON.parse(raw['old-lists.json'])).concat(refs.map(plane)),100000);assert.equal(graph.words.length,88948);assert.equal(new Set(graph.words.map(f=>f.join(','))).size,88948);assert.deepEqual(graph.stats,json('graph/stats.json'));
    const small=[],last=[];const names=folders('graph');assert.equal(names.length,38);
    for(const [i,k]of names.entries()){const w=graph.words.slice(i*2400,(i+1)*2400);assert.deepEqual(w,json('graph/'+k+'/words.json'));const r=json('prior/'+k+'/result.json');assert.equal(r.words,w.length);const live=remaining(w,r.rows,0);assert.deepEqual(live,r.next);assert.equal(live.length,r.survivors);for(const x of live)small.push(w[x]);}
    assert.equal(small.length,9391);const nms=folders('transfer');assert.equal(nms.length,8);
    for(const [i,k]of nms.entries()){const w=small.slice(i*1200,(i+1)*1200),r=json('transfer/'+k+'/record.json');assert.equal(r.total,w.length);const live=remaining(w,r.steps,462);assert.deepEqual(live,r.next);for(const x of live)last.push(w[x]);}
    assert.equal(last.length,1720);for(let k=0;k<8;k++)assert.deepEqual(last.filter((_,i)=>i%8===k),json('residual/shard-0'+k+'/words.json'));
  }
  const lower=certify(raw,b,bundle.d,corpus),population=require('./kernel/original/prefix-area-counts').counts(44,L)[L];
  const result={n,L,population,covered:true,inventory:88948,after462:9391,after753:1720,direct:1720,parts:[17,5,6,17],minimumDirectBillionths:lower};
  assert.deepEqual(result,json('result.json'));return mode==='all'?result:{part:'direct',count:corpus.length,minimum:lower};
}
module.exports={run};if(require.main===module)console.log(JSON.stringify(run(process.argv.slice(2))));