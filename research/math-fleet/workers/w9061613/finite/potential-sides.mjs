import { sectorCatalog } from './sector-tools.mjs';
function potentialFor(n,targetH,cap=3) {
 const start=Math.floor(n/2)-1, end=n-2-start, shapes=[[start,start],[start,end],[end,end],[end,start]],dim=[start,start,end,end];
 const cat=new Map();function get(a,b,k) {let key=[a,b,k].join();if(!cat.has(key))cat.set(key,sectorCatalog(a,b,k,2));return cat.get(key).fronts;}
 const keys=[new Set(),new Set(),new Set(),new Set()], edges=shapes.map(([a,b],side)=>{
  const next=(side+1)%4,w=dim[next],base=2**w;
  return Array.from({length:cap-1},(_,j)=>get(a,b,j+2).map(([h,v])=>{
    const from=side%2===0?v:h,raw=side%2===0?h:v,comp=base*base-1-raw,to=comp%base*base+Math.floor(comp/base);
    keys[side].add(from);keys[next].add(to);return [from,to];
  }));
 });
 const masks=keys.map(set=>[...set].sort((a,b)=>a-b)), ids=masks.map(list=>new Map(list.map((m,i)=>[m,i])));
 const arcs=edges.map((byCost,side)=>byCost.map(list=>{const flattened=new Uint32Array(2*list.length);
   for(let k=0;k<list.length;k++){flattened[2*k]=ids[side].get(list[k][0]);flattened[2*k+1]=ids[(side+1)%4].get(list[k][1]);}return flattened;}));
 function tryWeights(scale,target){
   const D=masks.map(ms=>new Int16Array(ms.length+1));let it=0;
   for(;it<12;it++){let changed=0;for(let s=0;s<4;s++){
    let src=D[s],dst=D[(s+1)%4],universal=src.reduce((v,x)=>Math.max(v,x),0)+target-(cap+1)*scale;
    for(let i=0;i<dst.length;i++)if(dst[i]<universal){dst[i]=universal;changed++;}
    for(let j=0;j<arcs[s].length;j++){let edge=arcs[s][j],delta=target-(j+2)*scale;for(let p=0;p<edge.length;p+=2){
      let z=src[edge[p]]+delta,at=edge[p+1];if(z>dst[at]){dst[at]=z;changed++;}}}
   }if(!changed){const data=D.map((a,s)=>({fallback:a[a.length-1],max:a.reduce((v,x)=>Math.max(v,x),0),values:masks[s].flatMap((m,i)=>a[i]===a[a.length-1]?[]:[[m,a[i]]])}));
    return {scale,target,rounds:it,data};}}
   return false;
 }
 let chosen=null;for(let scale=1;scale<=16;scale++){let threshold=Math.floor(scale*targetH/4)+1,c=tryWeights(scale,threshold);if(c){chosen=c;break;}}
 return {n,targetH,cap,chosen,catalogs:[...cat].map(([k,r])=>({key:k,nodes:r.nodes,fronts:r.fronts.length,terminals:r.solutions})),edgeVertices:masks.map(a=>a.length)};
}
function lowRing(n,H,minNine=2) {
 const a=Math.floor(n/2)-1,b=n-2-a,dims=[[a,a],[a,b],[b,b],[b,a]],width=[a,a,b,b],maps=new Map();
 function C(i,k){const [x,y]=dims[i],key=[x,y,k].join();if(!maps.has(key))maps.set(key,sectorCatalog(x,y,k,minNine).fronts);return maps.get(key);}
 function mate(x,w){let m=2**w,c=m*m-1-x;return c%m*m+Math.floor(c/m)}
 function group(L,i){const m=new Map();for(const z of L){let e=m.get(z[i]);if(!e)m.set(z[i],e=[]);e.push(z);}return m;}
 const examples=[],rows=[];
 for(let maximal=0;maximal<4;maximal++){
  const q=(i)=>(maximal+i)%4, types=[q(0),q(1),q(2),q(3)];
  for(let h0=Math.ceil(H/4);h0<=H-6;h0++)for(let h1=2;h1<=Math.min(3,h0);h1++)for(let h2=2;h2<=Math.min(3,h0);h2++){
   let h3=H-h0-h1-h2;if(h3<2||h3>3||h3>h0)continue;
   let posCost=[h0,h1,h2,h3];if(posCost.some((h,i)=>h===h0 && types[i]<maximal))continue;
   let A=h0<=3?C(types[0],h0):null,B=C(types[1],h1),Cen=C(types[2],h2),D=C(types[3],h3);
   let outIdx=t=>t%2===0?0:1, inIdx=t=>1-outIdx(t);
   let right=group(B,outIdx(types[1])),left=group(D,inIdx(types[3]));
   let closure=A?new Set(A.map(r=>r[0]+':'+r[1])):null;
   let three=0,four=0;
   for(let c of Cen){
    let bb=right.get(mate(c[inIdx(types[2])],width[types[2]])),dd=left.get(mate(c[outIdx(types[2])],width[types[3]]));if(!bb||!dd)continue;
    for(let w of bb)for(let z of dd){three++;
      let incoming=mate(z[outIdx(types[3])],width[types[0]]),outgoing=mate(w[inIdx(types[1])],width[types[1]]);
      let h=outIdx(types[0])===0?outgoing:incoming,v=outIdx(types[0])===0?incoming:outgoing;
      if(!closure||closure.has(h+':'+v)){four++;if(true)examples.push([types,posCost,[h,v],w,c,z]);}
    }
   }
   rows.push({types,posCost,three,four});
  }
 }
 return {n,H,minNine,rows,examples};
}
export { potentialFor, lowRing };
