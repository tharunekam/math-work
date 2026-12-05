export function translatedFragmentScreen(fragments, physicalFlags=null) {
 const N=2187;
 const fs=fragments.map(row=>row[1]);
 let index;
 function makeIndex(minus){
   const lookup=new Map();
   function addShape(a,b,c,k){
     const u=minus(b,a),v=minus(c,a),key=N*Math.min(u,v)+Math.max(u,v);
     if(!lookup.has(key))lookup.set(key,[]);
     lookup.get(key).push(k*N+a);
   }
   for(let k=0;k<fs.length;k++){
     const f=fs[k];
     for(let i=2;i<f.length;i++)for(let j=1;j<i;j++)for(let h=0;h<j;h++){
       addShape(f[i],f[j],f[h],k);addShape(f[j],f[h],f[i],k);addShape(f[h],f[i],f[j],k);
     }
   }
   return lookup;
 }
 return ({points,inside,allowed,axis,plus,minus,legal})=>{
   if(!index)index=makeIndex(minus);
   const seen=new Set(),mandatory=new Set(),signed=new Map();
   for(let i=2;i<points.length;i++)for(let j=1;j<i;j++)for(let h=0;h<j;h++){
     const a=points[i],u=minus(points[j],a),v=minus(points[h],a),hits=index.get(N*Math.min(u,v)+Math.max(u,v));
     if(!hits)continue;
     for(const entry of hits){
       const k=Math.floor(entry/N),shift=minus(a,entry%N),tag=k*N+shift;
       if(seen.has(tag))continue;
       seen.add(tag);
       const F=fs[k].map(x=>plus(x,shift)),shared=F.filter(x=>inside[x]);
       if(shared.length<3)throw Error('Invalid translated triangle index.');
       const fresh=F.filter(x=>!inside[x]);
       if(!fresh.length&&!physicalFlags)continue;
       const outside=fresh.find(x=>!allowed[x]);
       const reverseOutside=physicalFlags ? points.find(x=>physicalFlags[k*N+minus(x,shift)]===2) : undefined;
       if(!fresh.length&&reverseOutside===undefined)continue;
       const noEquality=outside!==undefined||reverseOutside!==undefined||fresh.length+points.length>27;
       const [x,y,z]=shared,d=axis(x,y),t=plus(x,plus(y,z));
       const equality=shared.length>3||!legal(d,t);
       if(equality){
         if(noEquality)return {terminal:['translated-fragment',k,shift,shared,outside??-1,fresh.length+points.length,...(reverseOutside===undefined?[]:[reverseOutside])],mandatory:[],restrictions:[]};
         for(const q of fresh)mandatory.add(q);
       }else if(noEquality){
         if(signed.has(d)&&signed.get(d)!==t)return {terminal:['incompatible-fragment-lines',k,shift,d,signed.get(d),t],mandatory:[],restrictions:[]};
         signed.set(d,t);
       }
     }
   }
   return {terminal:null,mandatory:[...mandatory],restrictions:[...signed].map(([d,t])=>[d,[t]])};
 };
}
export function combineNativeAndFragments(native,fragments) {
 return frame=>{
   const geometry=fragments(frame);
   if(geometry.terminal)return geometry;
   const n=native(frame);
   if(n.terminal)return n;
   return {...n,mandatory:[...new Set([...n.mandatory,...geometry.mandatory])],
     restrictions:[...(n.restrictions||[]),...geometry.restrictions]};
 };
}
