'use strict';
const fs=require('node:fs'),p=require('node:path'),a=require('node:assert/strict');
const j=k=>JSON.parse(fs.readFileSync(p.join(__dirname,k),'utf8'));
const source=k=>fs.readFileSync(p.join(__dirname,k),'utf8');
function mod(s){const m={exports:{}};new Function('module','require',s)(m,{main:null});return m.exports;}
function model(full){
 const scope=j('physical/scope.json'),root='./template',L=scope.L;
 const n=require(root+'/natural/natural-spectrum').calculate(45,require(root+'/natural/certified-two-mode'),require(root+'/natural/reflected-eigenvalues'),require(root+'/natural/natural-scale').integerScales);
 a.deepEqual(n,j('template/components/parity/natural.json'));
 const gram=require(root+'/components/parity/signed-gram').verify(n);a.deepEqual(gram,j('template/components/parity/gram.json'));
 const files={};for(const f of fs.readdirSync(p.join(__dirname,'template/components')))if(f.endsWith('.js'))files[f.replaceAll('__','/')]=source('template/components/'+f);
 files['sector-ky-fan.js']=source('template/components/parity/sector-ky-fan.js');const sector=files['sector-ky-fan.js'],cut=sector.indexOf('const GRAM=');a(cut>=0);a.deepEqual(JSON.parse(sector.slice(cut+11,sector.indexOf(';',cut))),gram);
 const raw=require(root+'/high/input').raw(),b=require(root+'/high/order45').open(raw),inputs={d:j('template/inputs/d.json'),p:Object.fromEntries(['row','lag','gram'].map(k=>[k,j('template/inputs/'+k+'.json')])),low:j('template/inputs/low.json')};
 if(full){require(root+'/high/run').run();a.deepEqual(b.inputs(),inputs);}
 
 for(const key of ['fusion.js','global-moments.js','row-moments.js','assignment-path.js'])files[key]=source('taylor/'+key);
 const O=require('./ingredients').calculate(files,raw,b,inputs,n,scope);a.deepEqual(O,j('physical/ingredients.json'));
 const K=mod(files['sector-ky-fan.js']),F=mod(files['model.js']);
 const M=F.build({...files,'trial-prices.json':JSON.stringify(O.trial)},raw,b,inputs,L,O.table,K,O.anti,n,true);
 const built=b.eng.assemble(45,b.A,inputs.d);const joint='joint-capacity-second.js',tag='const dmax=Math.floor',s=built.std[joint];a.equal(s.split(tag).length,2);
 const stock=built.runtime({sources:{...built.std,[joint]:s.replace(tag,'return {a};'+tag)},data:built.data}).get('joint-capacity-second').pricesForVariance(45,600,1700);
 const cond=require('./conditional/conditional'),dag=require('./conditional/energy-dag'),planes=cond.generate(n,mod(files['scale.js']).verifyScale,stock,dag,45,L,[]);a.deepEqual(planes,j('affine/planes.json'));
 return {M,cond,planes,n,scale:mod(files['scale.js']),L,b,raw,inputs};
}
module.exports={model};