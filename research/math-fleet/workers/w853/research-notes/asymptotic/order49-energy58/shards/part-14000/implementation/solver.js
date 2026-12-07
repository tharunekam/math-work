'use strict';
function moduleOf(s){const m={exports:{}};new Function('module',s)(m);return m.exports;}
function same(a,b,label){if(JSON.stringify(a)!==JSON.stringify(b))throw Error(label);}
function input(read,k){if(k==='physical.js')return read('actual-spectrum.js');if(['tighten.js','moremarks.js','subcell.js'].includes(k))return read('angular-prerequisites/'+k);return read('angular-prerequisites/base/'+k);}
function solveWords(read,L,words,observed=null) {
 const get=k=>input(read,k),model=moduleOf(read('word-medium.js')),physical=moduleOf(read('raw-geometry.js')),endpoint=moduleOf(read('endpoint.js')),ray=moduleOf(read('trial.js'));
 const base='graph/kernel/inputs/',core=moduleOf(get('graph/kernel/shell49.js')).open(k=>get(base+k)),K=core.eng.assemble(49,core.A,core.d);
 const priceModule=K.std['lattice-raw-price.js'],old='module.exports={pricesForVariance};';if(priceModule.split(old).length!==2)throw Error('missing price module');
 const approx=moduleOf(priceModule.replace(old,'module.exports={approximate};')).approximate(49),start=approx.map(z=>Number(z)/1e9),density=JSON.parse(get(base+'geometry49.json'));
 if(density.factor!=='1000001/1000000'||density.scaleDenominator!=='1000000000'||density.rows[0].n!==49)throw Error('wrong natural geometry');
 const naturalOverlap=Number(density.rows[0].trueOverlapBillionths),modelAt=model.open(get,L),features=modelAt.features(words),matrix=physical.build(49,approx),raw=words.map(w=>physical.value(49,w,matrix,naturalOverlap)),end=endpoint.all(words,start);
 const ids=Array.from({length:words.length},(_,i)=>i),firstGroups=model.groups(features,20000),firstScopes=firstGroups.map(g=>[...g.scope,[...physical.aggregate(raw,g.words),...endpoint.bounds(end,g.words)]]);
 const firstCells=modelAt.model.onWords(L,firstScopes),stage1=firstCells.map((c,i)=>[c,firstGroups[i].words.length]);let rest=[];
 for(let j=0;j<stage1.length;j++)if(!stage1[j][0][4])rest.push(...firstGroups[j].words);
 const groups=new Map();for(const i of rest){const key=[Math.floor(features[i][1]/5000),Math.floor(end[i][0]/1000000000)].join(',');if(!groups.has(key))groups.set(key,[]);groups.get(key).push(i);}
 const groupIds=[...groups.values()],trial=new Map(),vectors=ray.vectors(start),identity=Array.from({length:49},(_,i)=>i);
 for(const i of rest){const f=identity.slice(),w=words[i];for(let k=0;k<w.length;k+=2)f[w[k]]=w[k+1];const info=endpoint.factor(f,start);
  if(info.Fhi!==end[i][2])throw Error('changed endpoint calibration');trial.set(i,ray.trial(f,info.quant,info.Fhi,vectors));}
 const secondScopes=groupIds.map(g=>{const ft=[Math.min(...g.map(i=>features[i][1])),Math.max(...g.map(i=>features[i][2])),Math.min(...g.map(i=>features[i][3])),Math.min(...g.map(i=>features[i][4]))];
  const bounds=[...physical.aggregate(raw,g),...endpoint.bounds(end,g),...[true,false,false,false,true].map((isMin,j)=>(isMin?Math.min:Math.max)(...g.map(i=>trial.get(i)[j])))];return [...ft,bounds];});
 const secondCells=secondScopes.length?modelAt.model.onWords(L,secondScopes):[],records=secondCells.map((row,i)=>({row,words:groupIds[i]}));const remaining=records.filter(z=>!z.row[4]).flatMap(z=>z.words);
 const verified=words.length-remaining.length;
 const result={n:49,L,original:words.length,stage1,stage2:records,stage1Passed:words.length-rest.length,stage2Passed:rest.length-remaining.length,verified,remaining};
 if(observed)same(result,observed,'explicit word calculation');return result;
}
function fileGraph(read,L,fullInputs=true,fullGraph=true){
 const get=k=>input(read,k),raw=k=>get('graph/'+k),g=JSON.parse(read('permutations/graph.json'));
 if(g.n!==49||g.L!==L||!Number.isSafeInteger(g.count))throw Error('original word scope');
 const words=[];for(let j=0;j<g.count;j+=2000)words.push(...JSON.parse(read('permutations/word-'+j+'/words-'+j+'.json')));if(words.length!==g.count)throw Error('word count');
 if(fullInputs)moduleOf(raw('kernel/inputs/verify-inputs.js')).verify(k=>raw('kernel/inputs/'+k));
 if(fullGraph){const M=moduleOf(read('graph-engine/stream.js')).factory(raw,L),p=M.scalar(),source=JSON.parse(read('permutations/scalar/scalar.json'));
  same(p,source,'original unspecialized scalar');const refs=M.standard(),seeds=M.seedList(),bank='graph-engine/bank/';same(refs,JSON.parse(read(bank+'baseline/initial.json')),'standard planes');same(seeds,JSON.parse(read(bank+'baseline/centres.json')),'centers');
  for(let j=0;j<seeds.length;j+=8){const v=M.seeds(j,j+8);same(v,JSON.parse(read(bank+'part-'+j+'/planes-'+j+'.json')),'projected planes');refs.push(...v);}
  let at=0;const r=M.search(p,refs,(_f,w)=>{same(w,words[at++],'streamed band permutation');});if(at!==g.count||r.count!==g.count)throw Error('graph exhaustion');same(r.stats,g.stats,'full graph counts');
 }return words;
}
module.exports={solveWords,fileGraph};
if(require.main===module){const fs=require('node:fs'),path=require('node:path'),read=k=>fs.readFileSync(path.join(__dirname,k),'utf8'),L=40,words=fileGraph(read,L,!process.argv.includes('--cached-inputs'),!process.argv.includes('--cached-graph')),ans=solveWords(read,L,words,JSON.parse(read('receipt.json')));
 if(ans.remaining.length)throw Error('unverified band permutation');console.log(JSON.stringify({n:49,L,graphWords:words.length,stage1Groups:ans.stage1.length,stage1Passed:ans.stage1Passed,stage2Groups:ans.stage2.length,stage2Passed:ans.stage2Passed,remaining:0}));
}
