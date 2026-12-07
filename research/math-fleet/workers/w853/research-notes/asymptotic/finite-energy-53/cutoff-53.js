"use strict";
const fs=require('node:fs'),os=require('node:os'),path=require('node:path'),cp=require('node:child_process'),assert=require('node:assert/strict');
const here=__dirname,base=path.dirname(here),old55=path.join(base,'finite-energy-55-57'),old54=path.join(base,'finite-energy-54'),work=fs.mkdtempSync(path.join(os.tmpdir(),'w853-order53-')),root=path.join(work,'research-notes/asymptotic');
function copy(a,b){fs.mkdirSync(path.dirname(b),{recursive:true});fs.copyFileSync(a,b);}
function run(file,...args){try{return cp.execFileSync(process.execPath,['--max-old-space-size=240','--max-semi-space-size=2',file,...args.map(String)],{cwd:root,encoding:'utf8',maxBuffer:48000000});}catch(e){throw Error(file+' '+args.join(' ')+'\n'+(e.stderr||e));}}
const js=(file,...args)=>JSON.parse(run(file,...args)),read=f=>JSON.parse(fs.readFileSync(path.join(root,f),'utf8')),write=(f,v)=>fs.writeFileSync(path.join(root,f),JSON.stringify(v));
try{
 for(const f of fs.readdirSync(base))if(f.endsWith('.js')||f==='centered-esp-by-degree-21-169.json')copy(path.join(base,f),path.join(root,f));
 for(const f of ['../../arithmetic/natural-normalized-21-169.json','../../arithmetic/exact-cofactor-lags-21-60.json','../../arithmetic/natural-occupancy-37-54.json','../../arithmetic/column-block-capacity/four-block-certificate.js','../../arithmetic/column-block-capacity/tangent.js','../../arithmetic/column-block-capacity/transposition-panels.js','natural-profile/profile.json'])copy(path.resolve(base,f),path.resolve(root,f));
 for(const name of 'range-kernels signed-finite-angular prepare-small-order prepare-small-coarse coarse-small-panel lattice-small-high lattice-small-low exact-energy-path local-failure-thresholds build-lattice-prices expose-energy-costs'.split(' '))copy(path.join(old55,name+'.js'),path.join(root,name+'.js'));
 for(const name of 'primitive-gram primitive-assignment primitive-assignment65 primitive-conditional'.split(' '))copy(path.join(old54,name+'.js'),path.join(root,name+'.js'));
 for(const f of fs.readdirSync(here))if((f.endsWith('.js')&&f!=='cutoff-53.js')||f==='order53-selections.json')copy(path.join(here,f),path.join(root,f));
 run('setup-domain.js');const ranges=js('range-kernels.js');assert.deepEqual(ranges.raw,[478,504,686,882]);const cal=js('calibrate-domain53.js');assert.deepEqual(cal.orders,[53,53]);assert.equal(cal.normalized[0][2],'1193141364729');
 run('prepare-lower.js',53,53);run('make-medium53.js',53,53);run('build-lattice-prices.js');run('expose-energy-costs.js');run('static55.js');
 assert.deepEqual(js('check-overlay-domain.js').rawUpper,ranges.raw);assert.deepEqual(js('common-proposals55.js').orders,[53]);
 const orphan=js('block-without-capacity.js',53),full=js('full-odd-block-conditional.js',53);assert.deepEqual(orphan.rows.map(x=>x[0]),full.rows.map(x=>x[0]));orphan.rows=orphan.rows.map(([c,v],i)=>[c,String(BigInt(v)>BigInt(full.rows[i][1])?BigInt(v):BigInt(full.rows[i][1]))]);write('block-baseline-53.json',orphan);
 run('build-block-capacity-join.js');const reflected=js('high-reflected53.js');assert.deepEqual(reflected.interval,['.054','.126']);const cap=read('high-capacity-58.json');assert.deepEqual(cap.orders,[53,53]);assert.equal(cap.staticFrom,'.126');
 run('prepare-small-coarse.js',53);run('prepare-small-order.js',53);run('configure-dense.js');run('strengthen-primitives.js');run('prepare-past53.js');
 const energies=[];for(let L=2;L<=150;L+=2){const z=js('order53-energy.js',L);assert(z[0]===L);energies.push(z);}
 assert(energies.length===75&&152000>=54*53*53);
 console.log(JSON.stringify({order:53,naturalUpper:'1193141364729',energies,continuous:reflected.interval,staticFrom:cap.staticFrom},null,2));
}finally{fs.rmSync(work,{recursive:true,force:true});}

