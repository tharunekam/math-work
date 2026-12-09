'use strict';
function possibleAxes(cell){
 const {p,F,pins,dist,nonpins,labels}=cell,zero=[0,0],half=F.inv(2),n=pins.length;
 const add=(a,b)=>a.map((x,i)=>F.add(x,b[i])),sub=(a,b)=>a.map((x,i)=>F.sub(x,b[i])),mul=(a,c)=>a.map(x=>F.mul(x,c));
 const dot2=(v,w)=>F.sub(F.add(dist(v,zero),dist(w,zero)),dist(v,w));
 const axes=cell.freeAxes.map(ax=>{
   const [a,b]=ax.line.split(',').map(Number),u=[F.sub(0,b),a],[i,j]=ax.edges[0],o=mul(add(pins[i],pins[j]),half);
   const A=dist(u,zero),groups=new Map();
   pins.forEach((v,k)=>{const w=sub(o,v),B=dot2(w,u),C=dist(w,zero),key=B+','+C;
    if(!groups.has(key))groups.set(key,{B,C,indices:[]});groups.get(key).indices.push(k);});
   const w=[...groups.values()];
   if(w.length!==n-ax.edges.length||new Set(w.map(v=>v.B)).size!==w.length)throw Error('rim projection profile');
   return {o,u,A,w};
 });
 const bank=nonpins.filter(b=>b.fresh.length>=3);
 const evalQ=(axis,t)=>axis.w.map(({B,C})=>F.add(C,F.mul(t,F.add(B,F.scale(t,axis.A)))));
 function parameters(axis){
   const R=new Map();
   for(let y=0;y<bank.length;y++){const v=bank[y].fresh;
     for(let j=0;j<axis.w.length;j++)for(let i=0;i<j;i++){
       const a=axis.w[i],b=axis.w[j],inv=F.inv(F.minus(a.B,b.B)),dc=F.minus(a.C,b.C);
       for(let k=0;k<v.length;k++)for(let l=0;l<v.length;l++)if(k!==l){
         const r=F.scale(F.sub(F.sub(v[k],v[l]),dc),inv),w=evalQ(axis,r);
         if(w[i]!==v[k]||w[j]!==v[l]||new Set([...v,...w]).size>5)continue;
         if(!R.has(r))R.set(r,{r,w,gens:[]});R.get(r).gens.push({y,i,j,k,l});
       }
     }
   }return R;
 }
 return {axes,bank,evalQ,parameters,add,sub,mul};
}
function testBoard(cell,axid,axisData,par,anchorRequired=true){
 const {F,labels,pins,dist}=cell,{axes,bank,evalQ,add,mul}=axisData,{r,w}=par,old=new Set(labels),newSet=new Set(w),axis=axes[axid],k=axis.w.length;
 if(newSet.size!==k)return {collapsed:true};
 const base=new Set([...w,...labels]),spare=5-k;
 const x=add(axis.o,mul(axis.u,r)),sites=[...pins,x];
 const d0=sites.map((v,j)=>sites.slice(0,j).map(w=>dist(w,v)));
 const initial=new Map();
 for(const row of d0)for(const c of row)initial.set(c,(initial.get(c)||0)+1);
 const candidates=[];
 for(const [y,b] of bank.entries()){
   const q=b.x,ds=sites.map(p=>dist(p,q)),newv=new Set(ds.filter(c=>!base.has(c)));
   if(newv.size<=spare)candidates.push({p:q,ds,y});
 }
 const pure=new Map();
 for(const M of axes){
   for(let j=0;j<M.w.length;j++)for(let i=0;i<j;i++){
     const inv=F.inv(F.minus(M.w[i].B,M.w[j].B)),dc=F.minus(M.w[i].C,M.w[j].C);
     for(const a of newSet)for(const b of newSet){
       const t=F.scale(F.sub(F.sub(a,b),dc),inv),q=add(M.o,mul(M.u,t)),key=q.join(',');
       if(pure.has(key)||q.every((v,i)=>v===x[i]))continue;
       const ds=sites.map(p=>dist(p,q)),newv=new Set(ds.filter(c=>!base.has(c)));
       if(newv.size<=spare)pure.set(key,{p:q,ds,y:-1});
     }
   }
 }
 candidates.push(...pure.values());
 const table=candidates.map((q,j)=>candidates.slice(0,j).map(t=>dist(t.p,q.p)));
 const selected=[],freq=initial,novel=new Map();let maximum=9,large={},visits=0;
 function addEdge(d,inc){
   const c=(freq.get(d)||0)+inc;if(c)freq.set(d,c);else freq.delete(d);
   if(!base.has(d)){const v=(novel.get(d)||0)+inc;if(v)novel.set(d,v);else novel.delete(d);}
 }
 function visit(start,haveAnchor){
   visits++;const n=9+selected.length;
   if(haveAnchor||!anchorRequired){maximum=Math.max(maximum,n);
     if(n>=19){let rare=0;for(const v of freq.values())if(v<=n)rare++;const z=large[n]??={count:0,minRare:100};z.count++;z.minRare=Math.min(z.minRare,rare);}
   }
   for(let j=start;j<candidates.length;j++){
     if(anchorRequired&&!haveAnchor&&candidates[j].y<0)break;
     const edges=candidates[j].ds.concat(selected.map(i=>table[j][i]));
     for(const d of edges)addEdge(d,1);
     if(novel.size<=spare){selected.push(j);visit(j+1,haveAnchor||candidates[j].y>=0);selected.pop();}
     for(const d of edges)addEdge(d,-1);
   }
 }visit(0,false);
 return {maximum,large,visits,pool:candidates.length,pure:pure.size};
}
module.exports={possibleAxes,testBoard};
