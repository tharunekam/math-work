'use strict';
function open(files,raw,base,inputs,natural){
 function moduleOf(s){const m={exports:{}};Function('module','require',s)(m,{main:null});return m.exports;}
 const F=moduleOf(files.model),K=moduleOf(files.sector),P=moduleOf(files.trial),S=moduleOf(files['scale.js']),G=moduleOf(JSON.parse(base.A.low['source-and-inputs.json']).sources['exact-energy-path.js']),c=natural.scale.map(BigInt);
 if(natural.n!==46||!inputs.low.rows.every(x=>x.maxVariance===711643&&x.breaks.at(-1)>=72))throw Error('order or incomplete coarse prices');
 const scale=S.verifyScale(natural),patched={...files,'model.js':files.model,'sector-ky-fan.js':files.sector,'trial-price.js':files.trial};
 const old=patched['cover-model.js'];if(old.split('length:281').length!==2)throw Error('quarter grid');patched['cover-model.js']=old.replace('length:281','length:289');
 function ingredients(L,options={}){
  if(!Number.isSafeInteger(L)||L<=0||L%2)throw Error('energy');
  const {grids=[],local=[],conditioned=[],taylor=[],thresholds=[]}=options;
  const anti=K.priceAntidiagonal(c,L,G),trial={},table=[];
  for(const side of ['even','odd'])trial[side]=P.price(natural,L,G,P.adjoint(natural,side),side);
  const gridsModule=moduleOf(F.adaptGrid(files['physical-grid.js'])),moments=moduleOf(F.adaptGrid(files['site-moments.js'])),conditional=moduleOf(F.adaptGrid(files['raw-conditioned-site-prices.js'])),sites=moduleOf(F.adaptSites(files['site-bounds.js'])),reflected=moduleOf(F.adaptSites(files['reflected-boxes.js'])),folded=new Map();
  function boxes(D){if(!folded.has(D))folded.set(D,reflected.reflectedBoxes(c,L,G,D,sites.sites(c,L,G,D)));return folded.get(D);}
  for(const [lo,hi]of grids)table.push(gridsModule.priceGrid(46,L,lo,hi,c,G).values);
  for(const [D,lo,hi]of local)table.push({...moments.priceGrid(46,L,lo,hi,c,G,boxes(D)).values,scaleDelta:D});
  for(const [D,lo,hi]of conditioned)table.push(...conditional.priceGrid(46,L,lo,hi,c,G,thresholds.map(t=>[0,t]),boxes(D)).values.map(w=>({...w,cap:w.right,scaleDelta:D})));
  if(table.some(w=>w.bounds.length!==23||w.bounds.some(([a,b])=>a>b)))throw Error('reflected intervals');
  const proof=[];
  if(taylor.length){const gp=moduleOf(files['global-moments.js']),rp=moduleOf(files['row-moments.js']),gg=moduleOf(files['assignment-path.js']).paths(46,L);
   const fusion=moduleOf(files['fusion.js'].replaceAll('rows.length!==24','rows.length!==23').replaceAll('v.bounds.length!==24','v.bounds.length!==23').replace('v.bounds.slice(0,23).reverse()','v.bounds.slice().reverse()').replace('47000000n','46000000n'));
   for(const [D,lo,hi]of taylor){if(!local.some(([v,l,r])=>v===D&&l===lo&&r===hi))throw Error('missing unconditional local grid');proof.push(fusion.calculate(46,L,c,gg,lo,hi,D,gp,rp,true));}fusion.apply(table,proof);
  }
  return {scale,anti,trial,table,taylor:proof};
 }
 function model(L,parts){const M=F.build({...patched,'trial-prices.json':JSON.stringify(parts.trial)},raw,base,inputs,L,parts.table,K,parts.anti,natural,true);
  let at=0,count=0;for(const g of M.entries){if(g.row[0]!==at)throw Error('left endpoint');for(const row of g.cuts){if(row[0]!==at||row[1]<=at)throw Error('fine partition');at=row[1];count++;}if(at!==g.row[1])throw Error('right endpoint');}
  if(at!==711643||M.max!==at||count!==285)throw Error('full variance coverage');return M;}
 function record(M,row){globalThis.rawLimit48=null;const z=M.eval(row);if(z[0]!==row[0]||z[1]!==row[1]||!Number.isSafeInteger(z[2])||z[4]!==(BigInt(z[2])*100000n>1193503045604n))throw Error('natural threshold or interval');return z.slice(0,5);}
 return {ingredients,model,record};
}
function coarseCase(sc){const expected=[11961475,11931884,11908716,11888966,11878939,11873187,11867732,11863098,11860329,11857997,11855503,11853514,11854055,11855692,11857571,11856500,11893768],P=sc.ingredients(36,{grids:[[950,1050],[965,1035],[975,1025]]}),M=sc.model(36,P),rows=M.entries.map(q=>sc.record(M,q.row));if(JSON.stringify(rows.map(q=>q[2]))!==JSON.stringify(expected))throw Error('L36 whole table mismatch');return {order:46,L:36,goal:'1193503045604',domain:M.max,coarse:rows.length,fine:M.entries.reduce((s,q)=>s+q.cuts.length,0),passed:rows.filter(q=>q[4]).length,rows};}
module.exports={open,coarseCase};
