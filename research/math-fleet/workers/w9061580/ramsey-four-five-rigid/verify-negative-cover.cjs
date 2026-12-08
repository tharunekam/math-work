'use strict';
const {readFileSync}=require('node:fs');
const {join}=require('node:path');
const base=require('./verify-minimum-deficit.cjs');
function audit(A,B,read) {
  const requireFact=(p,msg)=>{if(!p)throw Error(msg)};
  const D=base.catalogData(A,[]),variance=A.map(base.variance);
  const t=B.map(g=>g.reduce((s,m)=>s+base.vertices(m).reduce((a,j)=>a+base.count(m&g[j]),0),0)/6);
  const negative=[],eight=[];
  for(let a=0;a<A.length;a++)for(let b=0;b<B.length;b++){
    const d=2*t[b]-30-variance[a];
    if(d<0)negative.push([a,b,d]);
  }
  for(let b=0;b<B.length;b++)if(t[b]===19){
    const tb=base.table(B[b]);let rows=0;
    for(let m=0;m<8192;m++)if(tb.pop[m]===8&&!tb.tri[m]&&tb.edges[m]+1<=15&&D.labeled[1].has(tb.enc[m]))rows++;
    eight.push([b,rows]);
  }
  eight.sort((a,b)=>a[1]-b[1]||a[0]-b[0]);
  const first=new Map,unrestrictedFiles=['negative-two-first-five.json','negative-two-next-six.json','indexed-one-first.json','indexed-one-next-24.json','indexed-one-next-26.json','indexed-one-through-first-hundred.json','codegree-two-first.json','codegree-two-second.json','codegree-two-third.json','codegree-two-fourth.json'];
  for(const f of unrestrictedFiles) {
    const record=read(f);
    for(const r of record.cases||[record]){
      requireFact(r.search.solutions===0&&r.D===2*t[r.root[1]]-30-variance[r.root[0]],f);
      first.set(r.root.join(','),true);
    }
  }
  const rest=read('negative-40-4430-complete.json');
  requireFact(rest.target.A===40&&rest.target.B===4430&&rest.all.range.join(',')==='0,165'&&rest.all.solutions===0,'final unrestricted pair');
  requireFact(rest.firstPart.through===85&&rest.firstPart.solutions===0&&rest.secondPart.slices.length===16&&rest.secondPart.slices.every((r,i)=>r.range.join(',')===[85+5*i,90+5*i].join(',')&&r.search.solutions===0),'complete A40 charts');
  first.set('40,4430',true);
  requireFact(negative.length===352&&eight.length===344,'catalogue counts');
  const minimum=negative.filter(x=>x[2]===-4);
  requireFact(minimum.length===1&&minimum[0].slice(0,2).join(',')==='44,4430','minimum');
  const exceptional=negative.filter(x=>x[0]!==44);
  requireFact(exceptional.length===7&&exceptional.every(([a,b])=>b===4430&&first.has(a+','+b)),'exceptional');
  requireFact(negative.every(([a,b,d])=>(a===44&&t[b]===19&&d===-2)||first.has(a+','+b)),'negative family');
  requireFact(A.every(g=>g.filter(m=>base.count(m)===1).length<=1)&&A[44].filter(m=>base.count(m)===1).length===1,'matching condition');
  const covered=Array(344).fill(false);
  let restrictedLeaves=0;
  function mark(i,b){
    requireFact(Number.isInteger(i)&&i>=0&&i<344&&eight[i][0]===b&&!covered[i],'id or duplicate '+i);
    covered[i]=true;
  }
  for(let i=0;i<95;i++){const b=eight[i][0];requireFact(first.has('44,'+b),'missing unrestricted '+i);mark(i,b)}
  const agg=read('matched-negative-two-tranches.json');
  for(const [lo,hi,k] of [[95,135,'balanced95_135'],[135,175,'balanced135_175']]){
    const r=agg[k];requireFact(r.solutions===0&&r.physicalLeaves>0,k);restrictedLeaves+=r.physicalLeaves;
    for(let i=lo;i<hi;i++)mark(i,eight[i][0]);
  }
  const strip=read('matched-twelve-terminal-rows.json').terminalZeroWitnessRows;
  requireFact(strip.length===12,'12 recorded roots');
  strip.forEach(([b,n],j)=>{mark(175+j,b);restrictedLeaves+=n});
  function add(r){
    mark(r.order,r.root[1]);requireFact(r.root[0]===44&&r.groups.length===3&&r.groups.every(g=>g.solutions===0),'opposite endpoint');
    restrictedLeaves+=r.groups.reduce((s,g)=>s+g.physicalLeaves,0);
  }
  for(const f of ['matching-187-219.json','matching-219-251.json'])read(f).forEach(add);
  const short=read('matching-partial-251-271-and-312-314.json');
  requireFact(short.solutionsEachGroup===0,'terminal matching aggregate');
  for(const [i,b,...ns] of short.rows){mark(i,b);restrictedLeaves+=ns.reduce((x,y)=>x+y,0)}
  for(const f of ['negative-matching-271-286-and-314-329.json','negative-matching-final.json'])read(f).rows.forEach(add);
  requireFact(covered.every(Boolean),'incomplete cover');
  return {minimumDeficitMinusFour:1,negativeDeficitMinusTwo:351,unrestrictedExceptional:7,orderedMatchingWitnesses:344,unrestrictedFirst:95,matchingRestricted:249,restrictedPhysicalLeaves:restrictedLeaves,remainingNegativeWitnesses:0};
}
if(require.main===module) {
  const [A,B]=base.inputs();console.log(JSON.stringify(audit(A,B,n=>JSON.parse(readFileSync(join(__dirname,n),'utf8')))));
}
module.exports={audit};