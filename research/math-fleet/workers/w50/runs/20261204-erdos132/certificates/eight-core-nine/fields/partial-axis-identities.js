'use strict';
function exactAxes(cell,shape,axisData){
 const {K,pins,linear,diff,dot}=shape,{two,add,sub,mul,div,neg,zero,one}=K,{F,z}=cell;
 const red=x=>K.residue(x,F,z);
 const axes=[];
 for(let j=0;j<cell.freeAxes.length;j++){
   const L=cell.freeAxes[j],[aa,bb]=L.edges[0],P=pins[aa],Q=pins[bb],o=P.map((a,k)=>div(add(a,Q[k]),two));
   const [a,b]=linear(diff(Q,P)),lead=K.isZero(a)?b:a,u=[neg(div(b,lead)),div(a,lead)];
   if(red(u[0])!==axisData.axes[j].u[0]||red(u[1])!==axisData.axes[j].u[1])throw Error('axis direction sign');
   const coeff=pins.map(T=>{const w=diff(o,T);return {B:mul(two,dot(w,u)),C:dot(w,w)};});
   const groups=axisData.axes[j].w.map(g=>{
     const row=coeff[g.indices[0]],{B,C}=row;
     if(red(B)!==g.B||red(C)!==g.C)throw Error('axis coefficient mismatch');
     for(const i of g.indices)if(!K.eq(B,coeff[i].B)||!K.eq(C,coeff[i].C))throw Error('accidentally merged axis spokes');
     return row;
   });
   axes.push({A:dot(u,u),o,u,w:groups});
 }
 return axes;
}
function verifyCollapsed(verifyFibers,pattern,record,cell,data,paramRows){
 const byBank=new Map();let width=0;
 for(let j=0;j<paramRows.length;j++)for(const par of paramRows[j].values())if(new Set(par.w).size<par.w.length){
  for(const gen of par.gens){
   const bank=data.bank[gen.y],key=bank.x.join(',');if(!byBank.has(key))byBank.set(key,[]);byBank.get(key).push({j,par,gen,bank});width++;
  }
 }
 let axes=null,checked=0;
 const inj=verifyFibers(pattern,record,cell,true,({bucket,shape,spokes,vanishes})=>{
   if(!axes)axes=exactAxes(cell,shape,data);const todo=byBank.get(bucket.x.join(','));if(!todo)return;
   const {K}=shape,{add,sub,mul,div}=K;
   const ds=cell.pins.map(p=>cell.dist(p,bucket.x));
   for(const {j,par,gen,bank} of todo){
     const i1=ds.indexOf(bank.fresh[gen.k]),i2=ds.indexOf(bank.fresh[gen.l]),a=axes[j].w[gen.i],b=axes[j].w[gen.j];
     const T0=div(sub(sub(spokes[i1][0],spokes[i2][0]),sub(a.C,b.C)),sub(a.B,b.B));
     const T1=div(sub(spokes[i1][1],spokes[i2][1]),sub(a.B,b.B));
     let reject=false;
     for(let h=0;h<par.w.length;h++)for(let g=0;g<h;g++)if(par.w[g]===par.w[h]){
       const c=axes[j].w[g],d=axes[j].w[h],B=sub(c.B,d.B);
       if(vanishes(add(mul(B,T0),sub(c.C,d.C)),mul(B,T1)))reject=true;
     }
     if(!reject)throw Error('unresolved fresh-palette collision');checked++;
   }
 });
 if(checked!==width)throw Error('missing root identity');
 return {checked,injectivity:inj};
}
module.exports={exactAxes,verifyCollapsed};
