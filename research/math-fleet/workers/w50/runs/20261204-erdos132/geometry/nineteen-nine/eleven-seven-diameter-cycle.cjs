'use strict';
const {makeGrade}=require('./eleven-seven-shell.cjs');
const {turnWords,seeded,nineQuartetTable}=require('./small-secondary-endpoints.cjs');
const {gram}=require('../../certificates/seventeen-diameter-graphs/verify_twelve_strong.js');
const {angleTest}=require('../../certificates/seventeen-diameter-graphs/convex-angle-order.js');
const {circleField}=require('../verify_eight_seven_chords.js');

function heptagonExtension(R){
 const {one,root,plus,minus,times,shift,gcd,without,constPoly,pack}=R;
 const x=shift([one],1),y=times(x,x),tr=Array.from({length:4},(_,i)=>plus([root(i)],[root(-i)])),old=tr.slice(1).map(T=>minus(constPoly(2),T));
 const fresh=tr.map(T=>minus(plus([one],y),times(x,T))),palette=old.concat(fresh);
 let g=[];for(const d of old){const scaled=times(y,d),product=palette.map(c=>minus(scaled,c)).reduce(times,[one]);g=gcd(g,product);}
 const excluded=times(x,minus(y,[one]));return pack(without(g,excluded));
}
function run(){
 const n=7,table=nineQuartetTable(gram),angular=angleTest(n,8,true),words=[];let grade,edges;
 const turns=turnWords(n,(idx,seed,s,p)=>{
  if(!grade){edges=idx.map(j=>p[j]);const base=makeGrade(n,edges,table);grade=arg=>{
   const r=base(arg);if(!r.ok)return r;const rule=angular(r.domains,r.circles);return rule?{ok:false,rule}:r;
  };}
  const q=grade({m:n,w:edges,seed});if(!q.ok)return {closed:true,root:q.rule};
  const keep=[],r=seeded(n,edges,grade,25000,q.domains,keep);
  if(r.frontier!==keep.length)throw Error('incomplete side ranks');
  words.push({s,nodes:r.nodes,words:keep.map(d=>d.map(x=>32-Math.clz32(x)).join(''))});
  return {closed:r.frontier===0,root:'search'};
 },true,7);
 const normalized=new Map();for(const r of words)for(const w of r.words){
  const alphabet=[...new Set(w)].sort(),normal=[...w].map(x=>alphabet.indexOf(x)+1).join('');
  if(!(r.s+r.s).includes([...r.s].reverse().join('')))throw Error('asymmetric turn word');
  normalized.set(normal,alphabet.length);
 }
 const histogram={};for(const k of normalized.values())histogram[k]=(histogram[k]||0)+1;
 return {turns,words,histogram,regularResidual:heptagonExtension(circleField(7))};
}
module.exports={run};
if(require.main===module)console.log(JSON.stringify(run()));
