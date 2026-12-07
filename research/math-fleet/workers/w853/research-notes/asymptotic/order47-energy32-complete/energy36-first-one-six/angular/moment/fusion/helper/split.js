'use strict';
function mod(s){const m={exports:{}};new Function('module','require',s)(m,{main:null});return m.exports;}
function ingredients(files,raw,base,inputs,natural,scope){
 const {L,grids,thresholds}=scope,K=mod(files['sector-ky-fan.js']),F=mod(files['model.js']),P=mod(files['trial-price.js']),G=mod(JSON.parse(base.A.low['source-and-inputs.json']).sources['exact-energy-path.js']),c=natural.scale.map(BigInt),goal=1193443547836n;
 if(natural.n!==47||!Number.isSafeInteger(L)||L<=0||L%2)throw Error('order/energy');
 const anti=K.priceAntidiagonal(c,L,G),site=mod(F.adaptGrid(files['physical-grid.js'])),table=grids.map(([lo,hi])=>site.priceGrid(47,L,lo,hi,c,G).values);
 if(scope.local?.length||scope.conditioned?.length){const bb=mod(F.adaptSites(files['reflected-boxes.js'])),sites=mod(F.adaptSites(files['site-bounds.js']));for(const [D,gr]of scope.local||[]){const x=bb.reflectedBoxes(c,L,G,D,sites.sites(c,L,G,D)),local=mod(F.adaptGrid(files['site-moments.js']));for(const [lo,hi]of gr)table.push({...local.priceGrid(47,L,lo,hi,c,G,x).values,scaleDelta:D});}for(const [D,lo,hi]of scope.conditioned||[]){const x=bb.reflectedBoxes(c,L,G,D,sites.sites(c,L,G,D)),cond=mod(F.adaptGrid(files['raw-conditioned-site-prices.js']));table.push(...cond.priceGrid(47,L,lo,hi,c,G,thresholds.map(t=>[0,t]),x).values.map(w=>({...w,cap:w.right,scaleDelta:D})));}}
 const trial={};for(const side of ['even','odd'])trial[side]=P.price(natural,L,G,P.adjoint(natural,side),side);
 return {anti,table,trial};}
function model(files,raw,base,inputs,natural,scope,components){const {L}=scope,K=mod(files["sector-ky-fan.js"]),F=mod(files["model.js"]),{anti,table,trial}=components;
 mod(files['scale.js']).verifyScale(natural);const full={...files,'trial-prices.json':JSON.stringify(trial)},M=F.build(full,raw,base,inputs,L,table,K,anti,natural,true);
return M;}
function engine(M,scope){const goal=1193443547836n,thresholds=scope.thresholds;
 const strict=v=>BigInt(v)*100000n>goal;function price(x){globalThis.rawLimit48=null;const base=M.eval(x);if(base[4]||!thresholds.length)return base;let from=x[2];const rows=[];for(const cap of [...thresholds.filter(t=>t>from),null]){globalThis.rawLimit48=cap;const z=M.eval([x[0],x[1],from,x[3]]);rows.push([from,cap,z[2]]);from=cap;}globalThis.rawLimit48=null;if(rows[0][0]!==x[2]||from!==null||rows.some((r,i)=>i&&r[0]!==rows[i-1][1]||r[1]!==null&&r[1]<=r[0]))throw Error('raw interval');const v=Math.max(base[2],Math.min(...rows.map(r=>r[2])));return [x[0],x[1],v,'raw-gradient',strict(v),rows];}
 function refine(x,level){const r=price(x);if(!level||r[4]||x[1]-x[0]<=1)return [r];const m=Math.floor((x[0]+x[1])/2);return [...refine([x[0],m,...x.slice(2)],level-1),...refine([m,x[1],...x.slice(2)],level-1)];}
 return {coarse(i){return price(M.entries[i].row);},slice(i,lo,hi){return M.entries[i].cuts.slice(lo,hi).flatMap(row=>refine(row,scope.depth||0));},cuts(i){return M.entries[i].cuts.length;},length:M.entries.length,max:M.max};}
module.exports={ingredients,model,engine};
