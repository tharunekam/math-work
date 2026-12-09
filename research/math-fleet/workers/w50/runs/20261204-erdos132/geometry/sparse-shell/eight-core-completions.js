/* Complete compatible and sparse physical completions in the single number field. */
'use strict';
const {geometry,candidates}=require('./eight-core-observers.js'),{analyze}=require('./eight-core-sparsity.js');
function grade(w,sol,goal,palette,alternateBank=null){
 const g=geometry(w,sol),{F,L,P,dist}=g,b=palette-L.length;if(b<0||(!alternateBank&&g.N-2*b<4))throw Error('unsupported old-spoke budget');
 const bank=alternateBank?alternateBank(g,b):candidates(g,b),v=P.concat(bank.V),D=v.map((q,i)=>v.map((p,j)=>i<g.N&&j<g.N?g.D[i][j]:dist(q,p))),K=D.map(a=>a.map(F.key)),old=new Set(L.map(F.key)),need=goal-g.N,pins=P.map((_,i)=>i),out=[],reason={};
 function visit(sel,start,extra){
  if(sel.length===need){
   const I=pins.concat(sel),matrix=I.map(i=>I.map(j=>D[i][j])),z=analyze(F,matrix);reason[z.kind]=(reason[z.kind]||0)+1;
   if(z.kind==='open'){const colors=L.slice(),ix=new Map(colors.map((v,j)=>[F.key(v),j])),word=[];
    for(let i=0;i<I.length;i++)for(let j=i+1;j<I.length;j++){const val=matrix[i][j],k=F.key(val);if(!ix.has(k)){ix.set(k,colors.length);colors.push(val);}word.push(ix.get(k));}
    const value=a=>a.slice(0,-1).map(t=>a.at(-1)===1n?String(t):t+'/'+a.at(-1));out.push({word:word.join(''),f:sol.f,lengths:colors.map(value)});
   }return;
  }
  for(let k=start;k<=v.length-(need-sel.length);k++){const e=new Set(extra);for(const s of bank.used[k-g.N])e.add(s);for(const a of sel)if(!old.has(K[a][k]))e.add(K[a][k]);if(e.size<=b)visit([...sel,k],k+1,e);}
 }visit([],g.N,new Set());return {prime:bank.p,root:bank.s,anchors:bank.anchors,bank:bank.V.length,reason,out};
}
module.exports={grade};
