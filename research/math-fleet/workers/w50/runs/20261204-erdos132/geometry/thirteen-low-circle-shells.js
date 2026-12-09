'use strict';
function lowShellCheck({n,p,order,U,host,points,B,oldSet,dist,mod,mul,plus,minus,power}){
 const need=n===7?3:2,offset=n===8?1:0;
 const exps=n===7?[0,2,4,6]:n===8?[1,3,5,7]:[2,4,6,8];
 const traces=exps.map(e=>mod(U[e]+U[(order-e)%order]));
 const scales=new Map(),key=v=>v.join(',');
 const shell=t=>Array.from({length:n},(_,i)=>[mul(t,U[(2*i+offset)%order]),mul(t,U[(order-2*i-offset+order)%order])]);
 let calibrationCliques=0,admissible=0;
 function candidates(anchor){
  if(scales.has(anchor))return scales.get(anchor);
  const val=[...new Set(B.map(j=>dist(points[j],points[anchor])))],set=new Set();
  for(let a=0;a<traces.length;a++)for(let b=0;b<a;b++){
   const inv=power(mod(traces[a]-traces[b]),p-2n);
   for(const u of val)for(const v of val)if(u!==v)set.add(mul(minus(u,v),inv));
  }
  const data=[];for(const t of set){if(!t)continue;
   const S=shell(t),spokes=S.map(s=>[...new Set(B.map(j=>dist(points[j],s)).filter(q=>!oldSet.has(q)))]);
   if(spokes.filter(q=>q.length<=8-oldSet.size).length>=need)data.push({S,spokes});
  }scales.set(anchor,data);return data;
 }
 function visit(picked,colors){
  calibrationCliques++;const y=picked[0].index;
  for(const {S,spokes} of candidates(y)){
   const fresh=spokes.map((v,j)=>[...new Set([...colors,...v,...picked.map(x=>dist(S[j],points[x.index]))].filter(q=>!oldSet.has(q)))]);
   function extend(chosen,start,P){
    if(chosen.length===need){admissible++;return;}
    for(let j=start;j<S.length;j++){let W=new Set([...P,...fresh[j],...chosen.map(k=>dist(S[j],S[k])).filter(q=>!oldSet.has(q))]);if(W.size+oldSet.size<=8)extend([...chosen,j],j+1,W);}
   }
   extend([],0,new Set());
  }
 }
 return {visit,result:()=>({calibrationCliques,admissible})};
}
module.exports={lowShellCheck};
