'use strict';
function mod(s){const m={exports:{}};new Function('module','require',s)(m,{main:null});return m.exports;}
function calculate(files,raw,base,inputs,natural,scope){
 const {L,grids,thresholds}=scope,K=mod(files['sector-ky-fan.js']),F=mod(files['model.js']),P=mod(files['trial-price.js']),G=mod(JSON.parse(base.A.low['source-and-inputs.json']).sources['exact-energy-path.js']),c=natural.scale.map(BigInt),goal=1193565691963n;
 if(natural.n!==45||!Number.isSafeInteger(L)||L<=0||L%2)throw Error('order/energy');
 const anti=K.priceAntidiagonal(c,L,G),site=mod(F.adaptGrid(files['physical-grid.js'])),table=grids.map(([lo,hi])=>site.priceGrid(45,L,lo,hi,c,G).values);
 if(scope.local?.length||scope.conditioned?.length){const bb=mod(F.adaptSites(files['reflected-boxes.js'])),sites=mod(F.adaptSites(files['site-bounds.js']));for(const [D,gr]of scope.local||[]){const x=bb.reflectedBoxes(c,L,G,D,sites.sites(c,L,G,D)),local=mod(F.adaptGrid(files['site-moments.js']));for(const [lo,hi]of gr)table.push({...local.priceGrid(45,L,lo,hi,c,G,x).values,scaleDelta:D});}for(const [D,lo,hi]of scope.conditioned||[]){const x=bb.reflectedBoxes(c,L,G,D,sites.sites(c,L,G,D)),cond=mod(F.adaptGrid(files['raw-conditioned-site-prices.js']));table.push(...cond.priceGrid(45,L,lo,hi,c,G,thresholds.map(t=>[0,t]),x).values.map(w=>({...w,cap:w.right,scaleDelta:D})));}}
 const taylorProof=[];if(scope.taylor?.length){const mix=mod(files['fusion.js']),path=mod(files['assignment-path.js']).paths(45,L),gp=mod(files['global-moments.js']),rp=mod(files['row-moments.js']);for(const [D,lo,hi]of scope.taylor){if(!table.some(row=>row.scaleDelta===D&&row.lo===lo&&row.hi===hi))throw Error('missing local box');taylorProof.push(mix.calculate(45,L,c,path,lo,hi,D,gp,rp,true));}mix.apply(table,taylorProof);} const trial={};for(const side of ['even','odd'])trial[side]=P.price(natural,L,G,P.adjoint(natural,side),side);
 return {anti,table,trial,taylorProof};}
module.exports={calculate};
