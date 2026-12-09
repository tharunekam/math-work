'use strict';
function pureParameters(patternId,shape,cell,data,exactAxes){
 const {K,dot,dist,diff,pins,labels}=shape,{zero,one,two,eq,isZero,neg,add,sub,mul,div}=K;
 const red=x=>K.residue(x,cell.F,cell.z),axs=exactAxes(cell,shape,data),T=axs.map(()=>new Map());
 const alg=(k)=>K.coefficients([String(k)]);
 let checked=0,sameRadiusCap=null;
 function inspect(j,t){
   const R=red(t),M=axs[j],S=M.w.map(a=>add(mul(t,add(mul(M.A,t),a.B)),a.C));
   if(S.some(a=>labels.some(b=>eq(a,b))))return;
   if(S.some((a,h)=>S.slice(0,h).some(b=>eq(a,b))))return;
   if(new Set(S.map(red)).size!==S.length)throw Error('accidentally collapsed free spokes');
   const w=data.evalQ(data.axes[j],R);
   if(w.some((x,h)=>x!==red(S[h])))throw Error('wrong parameter reduction');
   T[j].set(R,{r:R,w,gens:[]});
 }
 if(patternId===555){
   for(let j=0;j<axs.length;j++){
     const M=axs[j],H=div(neg(M.w.reduce((a,b)=>add(a,b.B),zero)),mul(alg(5),M.A));
     let selected=null;
     for(const a of M.w){
       const conditions=M.w.map(b=>({linear:add(add(a.B,b.B),mul(two,mul(M.A,H))),constant:sub(sub(a.C,b.C),mul(H,add(mul(M.A,H),b.B)))}));
       if(conditions.every(h=>!isZero(h.linear)||!isZero(h.constant))){selected=conditions;break;}
     }
     if(!selected)throw Error('a persistent signed-radius involution');
     for(const e of selected)if(!isZero(e.linear)){inspect(j,div(neg(e.constant),e.linear));checked++;}
   }
 }else if(patternId===563||patternId===692){
   // Recover the common circumcenter and recenter each direction at it.
   const P=pins[0],v=diff(pins[1],P);let i=2;
   while(isZero(sub(mul(v[0],diff(pins[i],P)[1]),mul(v[1],diff(pins[i],P)[0]))))i++;
   const w=diff(pins[i],P),[a,b]=shape.linear(v),[c,d]=shape.linear(w),den=mul(two,sub(mul(a,d),mul(b,c)));
   const n=dot(v,v),m=dot(w,w),O=[add(P[0],div(sub(mul(n,d),mul(b,m)),den)),add(P[1],div(sub(mul(a,m),mul(n,c)),den))];
   const R=dist(P,O);if(pins.some(p=>!eq(R,dist(p,O))))throw Error('noncircular core');
   const centerData=axs.map((M,j)=>{
     const shift=div(dot(diff(O,M.o),M.u),M.A);
     if(diff(O,M.o).some((a,k)=>!eq(a,mul(shift,M.u[k]))))throw Error('circumcenter off free axis');
     return {shift,A:M.A,B:M.w.map(a=>add(a.B,mul(two,mul(M.A,shift))))};
   });
   const F=cell.F,Or=O.map(red),zeroMod=[0,0];
   const dirSlots=[];
   for(const ax of axs){
     const r=F.sqrt(F.div(red(axs[0].A),red(ax.A)));
     for(const sign of [r,F.sub(0,r)]){
       const u=ax.u.map(x=>F.mul(sign,red(x)));
       const proj=cell.pins.map(q=>{
         const v=q.map((x,i)=>F.sub(x,Or[i]));
         return F.sub(F.add(cell.dist(u,zeroMod),cell.dist(v,zeroMod)),cell.dist(u,v));
       });dirSlots.push([...new Set(proj)]);
     }
   }
   sameRadiusCap=0;
   function same(start,chosen,seen){sameRadiusCap=Math.max(sameRadiusCap,chosen);
     for(let j=start;j<dirSlots.length;j++){const s=new Set([...seen,...dirSlots[j]]);if(s.size<=5)same(j+1,chosen+1,s);}
   }same(0,0,new Set());
   if(sameRadiusCap>=11)throw Error('common radius has a large directional set');
   for(let j=0;j<axs.length;j++)for(const N of centerData){
     const M=centerData[j];
     for(let a=0;a<M.B.length;a++)for(let b=0;b<a;b++)
       for(let c=0;c<N.B.length;c++)for(let d=0;d<N.B.length;d++)if(c!==d){
         const v=div(sub(M.B[a],M.B[b]),sub(N.B[c],N.B[d])),den=sub(mul(N.A,mul(v,v)),M.A);
         if(isZero(den))continue;
         const r=div(sub(M.B[a],mul(v,N.B[c])),den);if(isZero(r))continue;
         const u=mul(r,v),xs=M.B.map(h=>add(mul(r,add(mul(M.A,r),h)),R)),ys=N.B.map(h=>add(mul(u,add(mul(N.A,u),h)),R));
         if(xs.some(x=>labels.some(y=>eq(x,y)))||ys.some(x=>labels.some(y=>eq(x,y))))continue;
         if(xs.some((x,k)=>xs.slice(0,k).some(y=>eq(x,y)))||ys.some((x,k)=>ys.slice(0,k).some(y=>eq(x,y))))continue;
         if(xs.length+ys.filter(y=>!xs.some(x=>eq(y,x))).length>5)continue;
         checked++;inspect(j,add(r,M.shift));
       }
   }
 }
 return {T,checked,sameRadiusCap};
}
module.exports={pureParameters};
