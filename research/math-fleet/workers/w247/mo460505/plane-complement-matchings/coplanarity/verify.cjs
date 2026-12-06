#!/usr/bin/env node
'use strict';
const {models}=require('../models-and-word.json');
const program=require('./program.json');
function verify(models,data) {
 const id=Array.from({length:13},(_,i)=>i),results=[];
 for(const lines of models){
  const t=id.map(a=>id.map(b=>a===b?a:-1));
  for(const l of lines)for(const a of l)for(const b of l)if(a!==b)t[a][b]=l.find(c=>c!==a&&c!==b);
  function rotate(a,b,x){if(a===b)return x;const c=t[a][b];return x===a?b:x===b?c:x===c?a:x;}
  let triples=0,nongenerating=0,generating=0,assignments=0,postRanks={};
  for(const a of id)for(const b of id)for(const c of id){
   triples++;const param=[a,b,c];for(const [j,k]of data.parameters)param.push(t[param[j]][param[k]]);
   let fun=id.slice();
   for(const step of data.stages){
    function perm(ops){const p=id.slice();for(const [j,k]of ops){const u=param[j],v=param[k];for(let x=0;x<13;x++)p[x]=rotate(u,v,p[x]);}return p;}
    const q=perm(step),h=id.map(x=>t[x][q[x]]);
    fun=fun.map(y=>h[y]);
   }
   const rank=new Set(fun).size,inside=(a!==b&&b!==c&&c!==a&&c!==t[a][b]),u=rotate(a,b,c),v=t[t[c][a]][t[a][b]];
   if((u!==v)!==inside)throw Error('guard');
   if(inside){generating++;if(rank!==1)throw Error('failed generation');}else nongenerating++;
   postRanks[rank]=(postRanks[rank]||0)+1;
   const r=fun[a],s=t[u][t[v][r]];
   for(const d of id){const k=fun[d];let x=r;
    x=rotate(k,r,x);x=rotate(s,r,x);x=rotate(r,k,x);x=rotate(r,s,x);
    if(x!==r)throw Error('four-variable equation');assignments++;}
  }
  results.push({orderedTriples:triples,generating,nongenerating,polynomialImageRanks:postRanks,verifiedFourVariableAssignments:assignments});
 }
 return results;
}
function projective(program){
 const id=Array.from({length:15},(_,i)=>i),t=id.map(a=>id.map(b=>a===b?a:((a+1)^(b+1))-1));
 const comp=(p,q)=>q.map(x=>p[x]);
 function power(p,n){let q=id;while(n-- >0)q=comp(p,q);return q;}
 const mix=(w,u,v)=>comp(w,comp(u,comp(w,v)));
 const literal=t.map((_,a)=>t.map((_,b)=>{
   const A=t[a],B=t[b],C=t[t[a][b]],ab=comp(A,B),w1=power(ab,5),w2=power(mix(w1,comp(C,A),comp(A,C)),4);
   return power(mix(w2,comp(B,A),ab),5);
 }));
 for(const a of id)for(const b of id)for(const x of id){const c=t[a][b],expected=a===b?x:x===a?b:x===b?c:x===c?a:x;if(literal[a][b][x]!==expected)throw Error('PG line word');}
 const a=0,b=1,c=3,d=7,param=[a,b,c];for(const [i,j]of program.parameters)param.push(t[param[i]][param[j]]);let f=id;
 for(const stage of program.stages){let p=id;for(const [i,j]of stage)p=comp(literal[param[i]][param[j]],p);const h=id.map(x=>t[x][p[x]]);f=comp(h,f);}
 const u=literal[a][b][c],v=t[t[c][a]][t[a][b]],r=f[a],s=t[u][t[v][r]],k=f[d],z=literal[r][s][literal[r][k][literal[s][r][literal[k][r][r]]]];
 if(z===r||z!==s||f.some((x,i)=>x!==(i<7?r:i)))throw Error('PG negative control');
 return {points:15,binaryBasis:[1,2,4,8],planeCollapse:f.map(x=>x+1),rightHandSide:r+1,leftHandSide:z+1,checkedLiteralPointValues:15**3};
}
console.log(JSON.stringify({lineCycleStages:program.stages.length,lineCycles:program.stages.reduce((n,s)=>n+s.length,0),localTables:verify(models,program),projectiveControl:projective(program)},null,2));
