'use strict';
function moduleOf(text) {const m={exports:{}};new Function('module',text)(m);return m.exports;}
function same(a,b,msg){if(JSON.stringify(a)!==JSON.stringify(b))throw Error(msg);}
function gaps(direct){
 let at=0;const intervals=[];
 for(const c of direct.cells){if(c[0]!==at||!Number.isSafeInteger(c[1])||c[1]<=at)throw Error('angular scalar partition');
  if(!c[4]){if(intervals.length&&intervals.at(-1)[1]===c[0])intervals.at(-1)[1]=c[1];else intervals.push(c.slice(0,2));}
  at=c[1];}
 if(at!==direct.max||direct.loRaw!==0)throw Error('scalar domain');return intervals;
}
function intersections(original,failed){
 const out=[];
 for(const row of original)if(!row[6]){const start=out.length,ends=new Set([row[0],row[1]]);
  for(const [a,b] of failed){const l=Math.max(row[0],a),h=Math.min(row[1],b);if(l<=h){out.push([l,h,...row.slice(2)]);ends.add(l);ends.add(h);}}
  // Test every endpoint and each complementary open interval. Multiplication by two is exact.
  const pts=[...ends].sort((a,b)=>a-b),samples=pts.map(x=>2*x);
  for(let i=1;i<pts.length;i++)samples.push(pts[i-1]+pts[i]);
  for(const x of samples){const needed=failed.some(([l,h])=>2*l<=x&&x<=2*h)&&2*row[0]<=x&&x<=2*row[1];
   if(needed!==out.slice(start).some(a=>2*a[0]<=x&&x<=2*a[1]))throw Error('lost interval or endpoint');
  }
 }return out;
}
function verify(read,L=64,full=true) {
 const json=k=>JSON.parse(read(k)),root='certified-angular/',base=root+'base/';
 const resolve=k=>{if(k==='tighten.js'||k==='moremarks.js'||k==='subcell.js')return read(root+k);return read(base+k);};
 const d=moduleOf(read('pricing/direct.js')).direct(resolve,L);same(d,json('pricing/direct.json'),'original angular scalar');
 const g=gaps(d);same(g,json('pricing/summary.json').ranges,'all angular failure intervals');
 if(full)moduleOf(resolve('graph/kernel/inputs/verify-inputs.js')).verify(k=>resolve('graph/kernel/inputs/'+k));
 const model=moduleOf(read('graph-engine/stream.js')).factory(k=>resolve('graph/'+k),L),p=model.scalar();same(p,json('pricing/original.json'),'original local scalar and ordinary graph tests');
 const cuts=intersections(p.cuts,g);same(cuts,json('pricing/cuts.json'),'all closed interval intersections');if(cuts.length===0)throw Error('this packet expects a nonempty restricted graph');
 const bank='graph-engine/bank/',refs=model.standard(),seeds=model.seedList();
 same(refs,json(bank+'baseline/initial.json'),'standard supports');same(seeds,json(bank+'baseline/centres.json'),'reference permutations');
 for(let i=0;i<seeds.length;i+=8){const ps=model.seeds(i,i+8);same(ps,json(bank+'part-'+i+'/planes-'+i+'.json'),'exact support block '+i);refs.push(...ps);}
 const gr=model.search({...p,cuts},refs,()=>{throw Error('a band permutation survived the exhaustive graph');});
 const saved=json('enumeration/graph.json');same({n:49,L,count:gr.count,stats:gr.stats},saved,'entire graph census');
 if(gr.count!==0||gr.stats.some(v=>v.leaves!==0))throw Error('nonempty graph');
 return {n:49,L,wholeEnergy:true,scalarCells:d.cells.length,remainingVariance:g,closedGraphTests:cuts,states:gr.stats.reduce((v,g)=>v+g.visits,0),survivors:gr.count,fullInputs:full};
}
module.exports={gaps,intersections,verify};
if(require.main===module){const fs=require('node:fs'),path=require('node:path');const read=k=>fs.readFileSync(path.join(__dirname,k),'utf8');console.log(JSON.stringify(verify(read,64,!process.argv.includes('--cached-inputs')),null,2));}
