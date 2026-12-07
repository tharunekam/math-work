async function prime(I,programs){
 const base='b43db6285e2c5fe76cf8032d6ffb352e8467eb90',prev=await I.list(base),old=await I.blob(prev['model.js'].sha),run=await I.blob(prev['run.js'].sha);
 const marker="v['medium-primitive-54.js']=h;return v;";if(old.split(marker).length!==2)throw Error('original spectral module');
 const model=old.replace(marker,"if(!spectral.axes.axes.find(a=>a.parity===-1).brackets.slice(0,-1).every(r=>r[1]<=100000000000)||!spectral.axes.axes.find(a=>a.parity===1).brackets.slice(0,-1).every(r=>r[1]<=50000000000))throw Error('complementary spectral caps');h=m(files['signed-rayleigh.js']).attach(h,JSON.parse(files['trial-prices.json']));"+marker);
 const hook='const M=F.build(';if(run.split(hook).length!==2)throw Error('original solver');
 const cli=run.replace(hook,`require('./scale').verifyScale(natural);const P=require('./trial-price'),X=get('adjoints.json'),spec={};for(const side of ['even','odd'])spec[side]=P.price(natural,L,graph,X[side],side);
 assert.deepEqual(spec,get('trial-prices.json'));assert.deepEqual(table,get('row-tables.json'));
 files['signed-rayleigh.js']=read('signed-rayleigh.js');files['trial-prices.json']=JSON.stringify(spec);
 `+hook);
 const objects={...prev,'run.js':cli,'model.js':model,'trial-price.js':programs.pricer,'signed-rayleigh.js':programs.attacher,'signed-rayleigh.md':programs.proof,'scale.js':programs.scale,'adjoints.json':JSON.stringify(programs.adjoints)+'\n'};
 const id=await I.write(objects);return {id,model,cli};
}
function solve(z,pkg,programs,L,scope,existing){
 const mod=s=>new Function('module','require',s+';return module.exports')({},{main:null}),base=mod(z.source).open(z.raw),F=mod(pkg.model),K=mod(z.files['sector-ky-fan.js']),s=JSON.parse(z.files['spectral.json']),c=s.scale.map(BigInt),g=mod(JSON.parse(base.A.low['source-and-inputs.json']).sources['exact-energy-path.js']),a=K.priceAntidiagonal(c,L,g);
 const P=mod(programs.pricer),trial={};for(const side of ['odd','even'])trial[side]=P.price(s,L,g,programs.adjoints[side],side);
 const files={...z.files,'signed-rayleigh.js':programs.attacher,'trial-prices.json':JSON.stringify(trial),'angular-48-grid.js':programs.esp};
 let rows=existing||[];if(!existing){const gp=mod(F.adaptGrid(files['physical-grid.js'])).priceGrid;for(const [lo,hi]of scope.globalGrids)rows.push(gp(48,L,lo,hi,c,g).values);const sf=mod(F.adaptSites(files['site-bounds.js'])).sites,rf=mod(F.adaptSites(files['reflected-boxes.js'])).reflectedBoxes,lp=mod(F.adaptGrid(files['site-moments.js'])).priceGrid;for(const {D,grids}of scope.localGrids){const fold=rf(c,L,g,D,sf(c,L,g,D));for(const [lo,hi]of grids)rows.push({...lp(48,L,lo,hi,c,g,fold).values,scaleDelta:D});}}
 const M=F.build(files,z.raw,base,z.inputs,L,rows,K,a,s),groups=[];for(const [i,e]of M.entries.entries()){const coarse=M.eval(e.row);const cells=coarse[4]?[coarse]:e.cuts.map(r=>M.eval(r));groups.push({i,coarse,cells});}
 const cells=groups.flatMap(x=>x.cells),failed=cells.filter(x=>!x[4]),min=Math.min(...cells.map(x=>x[2]));let t=0;
 for(const [lo,hi,v,,ok]of cells){if(lo!==t||hi<=lo||ok!==(BigInt(v)*100000n>1193386972819n))throw Error('coverage');t=hi;}if(t!==682089)throw Error('endpoint');
 return {scope:{...scope,n:48,L,claimedWhole:failed.length===0},trial,groups,rows,result:{L,min,count:cells.length,failed:failed.length,first:failed[0]?.slice(0,2),last:failed.at(-1)?.slice(0,2),margin:String(BigInt(min)*100000n-1193386972819n)}};
}
async function seal(I,pkg,r){
 const t=await I.write({...await I.list(pkg.id),'scope.json':JSON.stringify(r.scope)+'\n','trial-prices.json':JSON.stringify(r.trial)+'\n','ledger.json':JSON.stringify(r.groups)+'\n','row-tables.json':JSON.stringify(r.rows)+'\n'});
 return {tree:t,...r.result,receipt:(await I.list(t))['ledger.json'].sha};
}