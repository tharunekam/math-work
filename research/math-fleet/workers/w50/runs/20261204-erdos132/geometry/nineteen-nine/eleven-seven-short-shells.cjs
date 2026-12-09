'use strict';
const {makeGrade}=require('./eleven-seven-shell.cjs');
const {graphOrbits,coverAtMost}=require('./diameter-blocks.cjs');
const {decide}=require('./branch-endpoints.cjs');
const {arbitraryPriority}=require('./primary-diameter-shell.cjs');
const {nineQuartetTable}=require('./small-secondary-endpoints.cjs');
const {gram,testPrincipal,mixed,circlePtolemyCheck}=require('../../certificates/seventeen-diameter-graphs/verify_twelve_strong.js');
const {angleTest}=require('../../certificates/seventeen-diameter-graphs/convex-angle-order.js');
function symmetryOrder(n,edges,priority){
 const id=Array.from({length:n},()=>[]),pairs=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){id[i][j]=id[j][i]=pairs.length;pairs.push([i,j]);}
 const old=new Set(edges.map(([a,b])=>id[a][b])),perms=[];
 for(const dir of [1,-1])for(let shift=0;shift<n;shift++){
  if(dir===1&&!shift)continue;const sigma=i=>(shift+dir*i+n)%n;
  if(!edges.every(([a,b])=>old.has(id[sigma(a)][sigma(b)])))continue;
  perms.push(priority.map(i=>{const [a,b]=pairs[i];return id[sigma(a)][sigma(b)];}));
 }
 return dom=>{let changed=false;for(const p of perms)for(let t=0;t<priority.length;t++){
  const i=priority[t],j=p[t];if(i===j)continue;const a=dom[i],b=dom[j];if(a===b&&!(a&(a-1)))continue;
  const hi=1<<(31-Math.clz32(b)),lo=a&-a,A=a&(2*hi-1),B=b&~(lo-1);
  if(!A||!B)return {ok:false,rule:'dihedral-minimum'};if(A!==a||B!==b){dom[i]=A;dom[j]=B;changed=true;}
  if(A===B&&!(A&(A-1)))continue;break;
 }return {ok:true,changed};};
}
function run(n,part=0,parts=1,limit=100000){
 const table=nineQuartetTable(gram),angle=angleTest(n,8,true),rows=[];
 const candidates=graphOrbits(n,7,n).map((edges,i)=>({edges,i})).filter(r=>!coverAtMost(r.edges,3)&&coverAtMost(r.edges,4));
 for(let k=part;k<candidates.length;k+=parts){
  const {i,edges}=candidates[k],base=makeGrade(n,edges,table),order=arbitraryPriority(n,edges),sym=symmetryOrder(n,edges,order);
  const cache=new Map(),ptolemy=new Map(),principal=testPrincipal(()=>false),words=[];
  function grade(arg){let seed=arg.seed;
   for(;;){const q=base({...arg,seed});if(!q.ok)return q;const r=sym(q.domains);
    if(!r.ok)return r;if(r.changed){seed=q.domains;continue;}
    if(q.domains.every(x=>!(x&(x-1)))){
     const d=q.domains,reason=angle(d,q.circles)||circlePtolemyCheck(n,d,q.circles,ptolemy)||mixed(n,d,cache,principal,gram);
     if(reason)return {ok:false,rule:reason};words.push(d.map(x=>32-Math.clz32(x)).join(''));
    }
    return q;
   }
  }
  const v=decide(n,edges,grade,limit,order);rows.push({i,edges,...v,words});
 }return rows;
}
module.exports={symmetryOrder,run};
if(require.main===module)console.log(JSON.stringify(run(...process.argv.slice(2).map(Number))));
