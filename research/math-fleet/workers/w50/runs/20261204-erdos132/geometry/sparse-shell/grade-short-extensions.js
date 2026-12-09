/* Reproduce the sparse high-rank extension gate against the public L6 input.
   node grade-short-extensions.js /absolute/path/to/L6.json */
'use strict';
const {grade}=require('./short-pin-dimension.js'),{unfold,cmb,index,hasKite,extensions,append}=require('./short-pin-extensions.js');
function sparse(w){
 const D=unfold(w);
 if(D.some(row=>row.some(c=>c>=0&&row.filter(t=>t===c).length>3)))return false;
 return !cmb(6,4).some(q=>hasKite(cmb(4,2).map(([i,j])=>D[q[i]][q[j]])));
}
function high(w){
 for(const seed of [1949,72931,6030125])for(const deg of [3,4,5]){
  const r=grade(w,deg,seed);if(r.cols-r.rank<=1)return false;
 }return true;
}
function run(patterns){
 const make=patterns.map((w,i)=>({i,w})).filter(({w})=>sparse(w)&&(Math.max(...w)<=3||high(w)));
 const H=index(make.map(q=>q.w)),seven=[],eight=[];
 for(const {i,w} of make){
  const v={i,raw:0,keep:[]};extensions(w,H,(_,D,J)=>{const b=append(D,J);v.raw++;
   const r=grade(b);if(r.cols-r.rank>1)v.keep.push(b.join(''));});seven.push(v);
 }
 for(const v of seven)for(const s of v.keep){
  let raw=0,remaining=0;extensions([...s].map(Number),H,(_,D,J)=>{raw++;const r=grade(append(D,J));if(r.cols-r.rank>1)remaining++;});
  eight.push({seed:v.i,word:s,raw,remaining});
 }
 return {seeds:make.map(q=>q.i),seven,eight};
}
module.exports={sparse,high,run};if(require.main===module)console.log(JSON.stringify(run(require(process.argv[2]).patterns)));
