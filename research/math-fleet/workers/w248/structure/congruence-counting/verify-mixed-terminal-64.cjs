'use strict';

const {solveModel}=require('./exposed-terminal-profile.cjs');
const {bottomRows}=require('./verify-mixed-and-paired-terminals.cjs');
const {enumerateCandidates}=require('./verify-terminal-through-32.cjs');
const fs=require('node:fs'),path=require('node:path');

function matrixKey(A){return A.join();}
function canonical(A){return A.find(x=>x!==0)<0?A.map(x=>-x):A;}
function product([a,b,c,d],[e,f,g,h]){
 return canonical([a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h]);
}
const marks=[[1,0,0,1],[0,-1,1,0],[1,1,0,1],[1,-1,0,1]];
function neighborhood(subset){
 const ans=new Map();
 for(const x of subset)for(const t of marks){
   const y=product(x,t);ans.set(matrixKey(y),y);
 }
 return ans;
}

function embeddedMinimum(q,s,shape){
 const universe=[...neighborhood(shape).values()];
 let minimum=Infinity,assignments=0;
 function choose(n,k,fn,start=0,selected=[]){
   if(k===0){fn(selected);return;}
   for(let i=start;i<=n-k;i++)choose(n,k-1,fn,i+1,[...selected,i]);
 }
 choose(universe.length,q+s,inds=>{
   const positions=inds.map(i=>universe[i]);
   const first=neighborhood(positions).size;
   choose(positions.length,s,split=>{
     const paired=positions.filter((_,i)=>!split.includes(i));
     minimum=Math.min(minimum,first+neighborhood(paired).size);
     assignments++;
   });
 });
 return {q,s,minimum,assignments};
}

function mixedCensus(T){
 const rows=[],repairs=[];
 for(let m=44;m<=64;m+=2)for(const s of [2,4]){
   const p=(m-s)/2;
   let partitions=0,deficient=0;
   for(let j=0;2*j<=p;j++){
     function split(rem,cap,parts,base){
       if(rem){
         for(let v=1;v<=Math.min(rem,cap);v++)split(rem-v,v,[...parts,v],base+T[v][0]);
         return;
       }
       partitions++;
       if(base>=2*m)return;
       deficient++;
       const unique=new Set(parts).size===parts.length;
       const left=unique?2*s:0;
       if(base+left>=2*m)return;
       let reason;
       if(s===2 && j>0 && parts.length===0 && base+8>=2*m)reason='near paired center';
       else if(s===2 && j===0 && unique && base+left+s>=2*m)reason='isolated right marks';
       else if(parts.join()==='6,6' && [[58,2,8],[60,4,8],[62,2,9],[64,4,9]].some(z=>z.join()===[m,s,j].join()))
         reason='six-cycle embedding';
       else throw Error('unpaid partition '+[m,s,j,parts,base]);
       repairs.push({m,s,j,parts,base,reason});
     }
     split(p-2*j,p,[],2*T[j][s/2]);
   }
   rows.push({m,s,partitions,deficient});
 }
 return {rows,repairs};
}

function verify(){
 const model=solveModel(3,31,4);
 const cusp=bottomRows(23).slice(-3);
 if(cusp[0][2]!==469 || cusp[2][2]!==862)throw Error('short rows');
 const geometries=enumerateCandidates(6,false,{slack:1,shapesOnly:true}).owned;
 if(geometries.length!==1||neighborhood(geometries[0]).size!==12)throw Error('six-cycle');
 const minimums=[[8,1],[8,2],[9,1],[9,2]].map(x=>embeddedMinimum(...x,geometries[0]));
 if(minimums.map(r=>r.minimum).join()!=='34,36,38,40')throw Error('transfer');
 const finite=fs.readFileSync(path.resolve(__dirname,'../../enumeration/signed-sphere-polynomials-2-1024.csv'),'utf8')
     .trim().split('\n').slice(1).map(l=>l.split(',').map(Number));
 if(finite.length!==1023||finite.some((r,i)=>r[0]!==i+2))throw Error('incomplete level scan');
 const relevant=finite.filter(a=>a[0]>=4&&a.at(-1)<=64);
 if(relevant.some(a=>a.at(-1)>a.at(-2)))throw Error('terminal comparison');
 return {round:model.round,cusp,minimums,...mixedCensus(model.profile),smallLevels:relevant.length};
}
if(require.main===module)console.log(JSON.stringify(verify()));
module.exports={mixedCensus,embeddedMinimum,verify};
