'use strict';
const fs=require('node:fs'),p=require('node:path'),a=require('node:assert/strict');
const j=k=>JSON.parse(fs.readFileSync(p.join(__dirname,k),'utf8'));
const source=k=>fs.readFileSync(p.join(__dirname,k),'utf8');
function run(L,full=false){
 const scope=j('scope-'+L+'.json'),expected=j('result-'+L+'.json'),root='./template';
 const n=require(root+'/natural/natural-spectrum').calculate(45,require(root+'/natural/certified-two-mode'),require(root+'/natural/reflected-eigenvalues'),require(root+'/natural/natural-scale').integerScales);
 a.deepEqual(n,j('template/components/parity/natural.json'));
 const gram=require(root+'/components/parity/signed-gram').verify(n);a.deepEqual(gram,j('template/components/parity/gram.json'));
 const files={};for(const f of fs.readdirSync(p.join(__dirname,'template/components')))if(f.endsWith('.js'))files[f.replaceAll('__','/')]=source('template/components/'+f);
 files['sector-ky-fan.js']=source('template/components/parity/sector-ky-fan.js');const sector=files['sector-ky-fan.js'],cut=sector.indexOf('const GRAM=');a(cut>=0);a.deepEqual(JSON.parse(sector.slice(cut+11,sector.indexOf(';',cut))),gram);
 const raw=require(root+'/high/input').raw(),b=require(root+'/high/order45').open(raw),inputs={d:j('template/inputs/d.json'),p:Object.fromEntries(['row','lag','gram'].map(k=>[k,j('template/inputs/'+k+'.json')])),low:j('template/inputs/low.json')};
 if(full){require(root+'/high/run').run();a.deepEqual(b.inputs(),inputs);}
 const rich=Array.isArray(scope.taylor)&&scope.taylor.length>0;if(rich){for(const key of ['fusion.js','global-moments.js','row-moments.js','assignment-path.js'])files[key]=source('taylor/'+key);}const calculator=rich?require('./taylor/calculate'):require(root+'/components/calculate');const r=calculator.calculate(files,raw,b,inputs,n,scope);a.deepEqual(expected,r);a.equal(r.L,L);a.equal(r.at,727401);a.equal(r.goal,'1193565691963');
 const dpSource=JSON.parse(b.A.low['source-and-inputs.json']).sources['exact-energy-path.js'],m={exports:{}};new Function('module','require',dpSource)(m,{main:null});const cap=require('./reachable').reachable(45,L,n,m.exports);a.deepEqual(cap,j('reachable-'+L+'.json'));
 const cells=r.entries.flatMap(t=>t.cells),kept=cells.filter(c=>c[0]<=cap.inclusiveCeiling),min=Math.min(...kept.map(c=>c[2]));
 a(kept.length>0);a(kept.every(c=>c[4]&&BigInt(c[2])*100000n>1193565691963n));return {n:45,L,population:require('./population').counts(44,L)[L],covered:true,count:cells.length,reachable:kept.length,minimum:min,maxVariance:cap.inclusiveCeiling};
}
module.exports={run};if(require.main===module){const argv=process.argv.slice(2),x=argv.indexOf('--shard'),scopes=x<0?j('energies.json'):[Number(argv[x+1])];for(const L of scopes)console.log(JSON.stringify(run(L,argv.includes('--full-inputs'))));}