'use strict';
const fs=require('node:fs'),p=require('node:path'),a=require('node:assert/strict'),read=k=>fs.readFileSync(p.join(__dirname,k),'utf8'),j=k=>JSON.parse(read(k));
function natural(){const n=require('./natural/natural-spectrum').calculate(45,require('./natural/certified-two-mode'),require('./natural/reflected-eigenvalues'),require('./natural/natural-scale').integerScales);a.deepEqual(n,j('components/parity/natural.json'));return n;}
function run(scope,expected){const n=natural(),g=require('./components/parity/signed-gram').verify(n);a.deepEqual(g,j('components/parity/gram.json'));const files={};for(const k of fs.readdirSync(p.join(__dirname,'components')))if(k.endsWith('.js'))files[k.replaceAll('__','/')]=read('components/'+k);files['sector-ky-fan.js']=read('components/parity/sector-ky-fan.js');const s=files['sector-ky-fan.js'],i=s.indexOf('const GRAM=');a(i>=0);a.deepEqual(JSON.parse(s.slice(i+11,s.indexOf(';',i))),g);
const raw=require('./high/input').raw(),b=require('./high/order45').open(raw),inputs={d:j('inputs/d.json'),p:Object.fromEntries(['row','lag','gram'].map(k=>[k,j('inputs/'+k+'.json')])),low:j('inputs/low.json')};
if(process.argv.includes('--full-inputs')){require('./high/run').run();a.deepEqual(b.inputs(),inputs);}
const r=require('./components/calculate').calculate(files,raw,b,inputs,n,scope);a.deepEqual(r,expected);a.equal(r.n,45);a.equal(r.at,727401);a.equal(r.goal,'1193565691963');a.equal(r.missing,0);a(BigInt(r.minimum)*100000n>1193565691963n);
return {order:45,L:r.L,strict:true,varianceEnd:r.at,directedMinimum:r.minimum,cells:r.count};}
module.exports={run};if(require.main===module)console.log(JSON.stringify(run(j('scope.json'),j('result.json'))));
