"use strict";
const fs=require('node:fs'),path=require('node:path');
const inputs={
  '51PSDkit':'kernel-modules-and-derived.json',
  '51edge':'assignment-and-scalars.json',
  '51gram':'primitive-gram.json',
  '51source':'cell-runtime.js',
  '51shapes':'finite-site-caps.json',
  '51rowskit':'small-moment-prices.json','51HigherRow':'higher-row-moments.js','51EarlySecond':'early-second-moment.js','51Refine':'refine-variance-cell.js'
};
function load(name){
  const filename=path.join(__dirname,inputs[name]);
  return (name==='51source'||name==='51HigherRow'||name==='51EarlySecond'||name==='51Refine')?fs.readFileSync(filename,'utf8'):JSON.parse(fs.readFileSync(filename,'utf8'));
}
function compute(row, advanced=false) {
const K=load('51PSDkit'), P=load('51edge'), gram=load('51gram'),core=mod(load('51source')), M = k=>mod(K.map[k+'.js']), L=row.L;
P.sources=M('dumbbell-correction51').adapt(P.sources);P.sources=M('positive-block-correction51').adapt(P.sources);
const mods=[M('binding-schatten51'),M('joint-exp-shift')];if(row.method!=='original'){Object.assign(P.data,K.data);P.sources['reflected-cell51.js']=K.map['reflected-cell51.js'];if(row.method==='graph'){if(advanced){P.data['small-moment-rows51.json']=load('51rowskit');mods.push(M('binding-small-moments51'),M('signed-quintic51'),...(row.higher?[mod(load('51HigherRow')),mod(load('51EarlySecond'))]:[]));}P.sources=M('threshold-and-moments51').adapt(P.sources,mods);}else for(const m of [M('binding-reflected51'),...mods,M('binding-cumulative51')])P.sources=m.adapt(P.sources);}
if(row.geometryCap!=null)P.data['inputs-58-60.json'].mediumShape=load('51shapes')[row.geometryCap];
if(row.price.kind==='conditioned'){P.sources['conditioned-gram.js']=K.map['conditioned-gram.js'];P.sources=M('conditioned-assignment').setup(P.sources,['past','row','left']);}
if(advanced&&row.method!=='graph'){const moments=load('51rowskit');P.data['small-moment-rows51.json']=moments;for(const m of [M('binding-small-moments51'),M('signed-quintic51'),...(row.higher?[mod(load('51HigherRow'))]:[]),...(row.second?[mod(load('51EarlySecond'))]:[]),...(row.refine?[mod(load('51Refine'))]:[])])P.sources=m.adapt(P.sources);}
const E=core.runtime(P);if(row.method==='graph'){let src=load('51source').replace('if(local.failures.length){','if(false){');if(row.edge)src=src.replaceAll("'past-assignment'","'edge-assignment'").replaceAll("'past-assignment65'","'edge-assignment65'");const a=mod(src).local51(P,gram,L,row.mode);E.data['priced-local-'+L+'.json']=a.local;E.data['primitive-price-'+L+'.json']=a.price;let name='threshold-grid';if(L<=44){const steps=Array.from({length:36},(_,i)=>2*i),raw=E.get('lattice-raw-price').pricesForVariance(51,L,steps),joint=E.get('lattice-joint-price').pricesForVariance(51,L,steps);E.data['variance-51-51-exact.json']={rows:[raw],jointRows:[joint]};const mark="P=require('./variance-51-51-'+ss+'.json')";name='threshold-exact';E.sources[name+'.js']=E.sources['threshold-grid.js'].replace(mark,'P=require("./variance-51-51-exact.json")');}a.cuts=E.call(name,L);return a;}
if(row.price.kind!=='base'){const f=row.price.kind==='conditioned'?'edge-assignment':row.price.kind;E.data['primitive-price-'+L+'.json']=E.get(f).table(51,L,gram);}
E.data['probe.json']={n:51,L,failures:[{rawMinimum:0}]};return E.call(row.price.kind==='base'?'energy-reflected-direct':'direct-primitive-54','probe.json',row.grid);
}function mod(s){const m={exports:{}};new Function("module",s)(m);return m.exports;}
const [operation,energy,receipt]=process.argv.slice(2),L=Number(energy);
const prior=load('51PSDkit').data['repairs.json'].find(r=>r.L===L);
let row,enhanced=false;
if(operation==='prior'&&prior)row=prior;
if(['signed','higher','second','refine'].includes(operation)){row={L,higher:operation!=='signed',second:operation==='second'||operation==='refine',refine:operation==='refine',method:'power',grid:'fine',price:{backend:'exact',kind:'conditioned'},geometryCap:Math.ceil(1000*L/2601)};enhanced=true;}
if(operation==='inherit'&&prior){row={...prior,higher:true,geometryCap:Math.max(20,Math.ceil(1000*L/2601))};enhanced=true;}
if(operation==='threshold'||operation==='newthreshold'){row={L,higher:operation==='newthreshold',method:'graph',mode:'dense',edge:true,price:{backend:'exact',kind:'edge-assignment'},geometryCap:Math.ceil(1000*L/2601)};enhanced=true;}
if(!row)throw Error('expected prior|signed|threshold and a supported even energy');
const out=compute(row,enhanced);
if(receipt)require('node:assert/strict').deepEqual(out,JSON.parse(fs.readFileSync(receipt)));
else process.stdout.write(JSON.stringify(out)+'\n');
