'use strict';
const fs=require('node:fs'),p=require('node:path'),mod=require('./port');
const input=require('./corrected/input/run').inputs(),natural=require('./corrected/input/high/initial/spectral.json');
const read=(name)=>fs.readFileSync(p.join(__dirname,name),'utf8');
function getFiles(){const f={};for(const name of ['angular/curve.js','angular/tighten.js','angular/moremarks.js','baseline-source.js','cover-model.js','physical-grid.js','site-moments.js','site-bounds.js','reflected-boxes.js'])f[name]=read('legacy/upstream/'+name);
for(const n of ['raw-conditioned-site-prices.js','scale.js','angular-48-grid.js','signed-rayleigh.js','two-eigenvalues.js'])f[n]=read('legacy/'+n);
for(const [k,n]of [['model','model.js'],['sector','sector-ky-fan.js'],['trial','trial-price.js']])f[k]=read('sector/'+n);
for(const n of ['global-moments.js','row-moments.js','assignment-path.js'])f[n]=read('taylor/'+n);f['fusion.js']=read('fusion/fusion.js');return f;}
function original(){return mod.open(getFiles(),input.raw,input.b,input.p,natural);}
if(require.main===module)console.log(JSON.stringify(mod.coarseCase(original())));module.exports={original,getFiles};
