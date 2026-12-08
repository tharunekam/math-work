'use strict';
const {S,int,neg,frac,minus,radical}=require('./six-higher-model-nine-real-census.js');
const {square}=require('./six-higher-model-one-real-intervals.js');
const {physicalBatch}=require('./five-high-models/physical-intervals.js'),{core}=require('./five-circular-eight-three-real-populations.js'),{fourFixedSpokes}=require('./five-circular-eight-four-fixed-spokes.js'),{antipodalFifth}=require('./five-circular-eight-antipodal-fifth.js');
function aggregate(mode,hosts,fields,maxDepth=40){const four=mode==='fixed',bank=four?fourFixedSpokes():antipodalFifth(),min=four?1:4,rows=fields.map(r=>({i:r.index,scale:r.scale,survivor:r.joined.filter(q=>q.atoms.length||q.wild.length>=min)}));
 function geometry(_,T){const c=frac(T,2n),P=[c,radical(minus(int(1),square(c)))];return (Q,B,ids)=>{if(four&&Q.some(t=>t[1]-t[0]>S/(1n<<22n)))return {};const chart=core(P,Q),words=ids.map(i=>B.records[i].word);if(!four){const n=chart.population(P.map(neg),words);return n===null?{}:{upper:n};}let upper=0;
 for(const w of words){const X=chart.observer(chart.H,w);if(!X)return {};for(const [x,word] of [[X,w],[[X[0],neg(X[1])],[w[1],w[0],w[3],w[2]]]]){const candidates=chart.fifths(x,word);if(candidates===null)return {};for(const r of candidates){const g=chart.population(r);if(g===null||g>=12)return {};upper=Math.max(upper,g);}}}return {upper};};}
 return physicalBatch(0,hosts.map(q=>({realBoxes:q.realRoots.map(t=>t.join(','))})),rows,maxDepth,{bank,min,geometry});}
module.exports={aggregate};