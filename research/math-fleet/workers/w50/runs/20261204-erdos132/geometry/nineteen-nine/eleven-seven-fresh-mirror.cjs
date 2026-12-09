'use strict';
const {canonical,ranks,admitsFour}=require('./eleven-seven-saturated-mirror.cjs');
const {model,kindFor,eliminates}=require('./eleven-seven-mirror-field.cjs');
const {integerPolynomials}=require('../verify_eight_seven_chords.js');
const Z=integerPolynomials(),S=1<<20,id=Array.from({length:7},()=>[]);let e=0;
for(let i=0;i<7;i++)for(let j=i+1;j<7;j++)id[i][j]=e++;
function run(data){
 const words=[...new Set(data.words.flatMap(r=>r.words.map(canonical)))].filter(w=>w.includes('6')&&!w.includes('7'));
 return words.map(w=>{
  const k=kindFor(w),{R,L,forbidden}=model(k),groups={};let param=[];
  for(const [s,u]of Object.entries(L)){const q=w[id[Number(s[0])][Number(s[1])]];if(groups[q])param=Z.gcd(param,R.norm(R.minus(groups[q],u)));else groups[q]=u;}
  if(!param.length)throw Error('unconstrained heptagram');for(const f of forbidden)if(f.length>1)param=Z.without(param,f);
  const rankWord=[...w].map(Number),counts={parameter:0,smallBoxes:0,fresh:0,frontier:0};
  function visit(a,b,d){
   counts.parameter++;const t=k===2?a:b;if(eliminates(param,...t,S))return;
   const v=ranks(rankWord,a,b);if(!v)return;
   if(d<16){const A=(a[0]+a[1])/2,B=(b[0]+b[1])/2;
    for(const x of [[a[0],A],[A,a[1]]])for(const y of [[b[0],B],[B,b[1]]])visit(x,y,d+1);return;}
   counts.smallBoxes++;
   const gap=4*S-v.L.at(-2)[1],lower=Math.floor(gap*gap/(16*S));
   function fresh(F){
    counts.fresh++;const labels=[...v.L.slice(0,-1),F,v.L.at(-1)];
    if(!admitsFour(v.p,labels,()=>true,5))return;
    if(F[1]-F[0]<=64){counts.frontier++;return;}
    const mid=Math.floor((F[0]+F[1])/2);fresh([F[0],mid]);fresh([mid,F[1]]);
   }
   fresh([lower,4*S]);
  }
  visit([0,S],[0,S],0);if(counts.frontier)throw Error('unresolved fresh lengths');
  return {word:w,kind:k,polynomial:param.map(String),counts};
 });
}
module.exports={run};
if(require.main===module)console.log(JSON.stringify(run(require('./eleven-seven-diameter-cycle.json'))));
