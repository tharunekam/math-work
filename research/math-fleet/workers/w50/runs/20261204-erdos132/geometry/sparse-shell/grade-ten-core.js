/* Complete six- and seven-point census for the ten-site, seven-hue high-rank obstruction. */
'use strict';
const {cmb,unfold,hasKite}=require('./short-pin-extensions.js');
const {accept,index,ext}=require('./ten-core-extensions.js');
const {canonical}=require('./short-canonical.js');
const {grade}=require('./short-pin-dimension.js');
function latent(){const E=cmb(6,2),out=new Set();let raw=0;
 for(const T of cmb(15,3)){
  const a=T.map(i=>E[i]);if(a[0].some(i=>a[1].includes(i)&&a[2].includes(i)))continue;
  const w=Array(15).fill(-1);T.forEach(i=>w[i]=0);
  function pair(h){const i=w.indexOf(-1);if(i<0){const D=unfold(w);for(const S of cmb(6,4)){
   const q=cmb(4,2).map(([a,b])=>D[S[a]][S[b]]);if(new Set(q).size<=2||hasKite(q))return;}
   raw++;out.add(canonical(w));return;}
   w[i]=h;for(let j=i+1;j<15;j++)if(w[j]===-1&&!E[i].some(a=>E[j].includes(a))){w[j]=h;pair(h+1);w[j]=-1;}w[i]=-1;
  }pair(1);
 }return {raw,rows:[...out]};
}
function sieve(A){
 const hist={},hi=[];for(const s of A){const w=[...s].map(Number),z=grade(w);let h=z.cols-z.rank;
  if(h>1){const b=grade(w,4);h=Math.min(h,b.cols-b.rank);}hist[h]=(hist[h]||0)+1;if(h>1)hi.push(s);
 }return {hist,hi};
}
function run(P){const seeds=P.map((w,i)=>accept(w)?i:-1).filter(i=>i>=0),H=index(seeds.map(i=>P[i]),5),base=new Set(),census=[];
 for(const i of seeds){let raw=0;ext(P[i],H,w=>{raw++;base.add(canonical(w));});census.push(raw);}
 const first=sieve(base),b=latent(),second=sieve(b.rows),S=first.hi.concat(second.hi),H6=index(S.map(s=>[...s].map(Number)),6);
 let raw=0;const terminal=new Set();for(const s of S)ext([...s].map(Number),H,w=>{raw++;terminal.add(canonical(w));},H6);
 return {seeds,census,anchoredClasses:base.size,anchored:first,unanchoredRaw:b.raw,unanchoredClasses:b.rows.length,
  unanchored:second,labeledSixIndex:H6.size,terminalRaw:raw,terminalClasses:[...terminal],terminal:sieve(terminal)};
}
module.exports={latent,sieve,run};if(require.main===module)console.log(JSON.stringify(run(require(process.argv[2]).patterns)));
