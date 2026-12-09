'use strict';
const {matrix}=require('./seven-core-transversal-index.cjs');
const {prepare}=require('./singleton-octad-next-point.cjs');
const {anchor,observerRows}=require('./moving-spectrum-slices.cjs');
const {classifier}=require('./moving-octad-observers.cjs');
function radialWords(word,small,octads){
 const w=Array.from(word,Number),A=matrix(w,7),g=prepare(7,small,octads),tests=g.compile(A).filter(t=>t.k===6),count=new Uint8Array(7),spokes=new Uint8Array(7),groups=Array.from({length:21},()=>[]);
 const pairs=[];for(let i=0;i<7;i++)for(let j=i+1;j<7;j++)pairs.push([i,j]);for(const c of w)count[c]++;
 function check(){if(count.some(x=>x<2))return;const pair=[];for(let i=0;i<7&&pair.length<2;i++)if(spokes[i]===6)pair.push(i);
  if(pair.length<2)return;for(const t of tests){let code=0;for(const i of t.P)code=7*code+spokes[i];if(!g.ok(t,code))return;}
  const k=pairs.findIndex(([a,b])=>a===pair[0]&&b===pair[1]);groups[k].push(Array.from(spokes).join(''));}
 function visit(i){if(i===7){check();return;}for(let k=0;k<7;k++){count[k]++;spokes[i]=k;visit(i+1);count[k]--;}}
 visit(0);return {groups,pairs};
}
function uniqueObservers(word,small,octads,lo=0,hi=21){
 const w=Array.from(word,Number),{groups,pairs}=radialWords(w,small,octads),result={word:w.join(''),lo,hi,profiles:groups.map(x=>x.length),finite:[],generic:[],nodes:Array(8).fill(0),leaves:{}};
 if(!groups.slice(lo,hi).some(x=>x.length))return result;
 const state=anchor(w,7);if(state.q!==7||state.cell.coeff.length!==7)throw Error('the full seven-label ambient Gram algebra is required');const evaluate=classifier(state.cell,w,small,result);result.paletteVariables=state.q;result.base=[state.cell.source,state.cell.target];
 const leaf=k=>result.leaves[k]=(result.leaves[k]||0)+1;
 function visit(order,spokes,words){
  const h=spokes.length;result.nodes[h]++;
  if(h>=3){const z=evaluate(observerRows(state,order.slice(0,h),spokes));
   if(z.empty){leaf('zero');return;}if(z.finite!==undefined){leaf('finite');return;}
   if(h===7){result.generic.push(words[0]);leaf('generic');return;}
  }
  const by=Array.from({length:7},()=>[]);for(const w of words)by[Number(w[order[h]])].push(w);for(let c=0;c<7;c++)if(by[c].length)visit(order,[...spokes,c],by[c]);
 }
 for(let k=lo;k<hi;k++)if(groups[k].length){const order=[...pairs[k],...Array.from({length:7},(_,i)=>i).filter(i=>!pairs[k].includes(i))];visit(order,[6,6],groups[k]);}
 return result;
}
module.exports={radialWords,uniqueObservers};
