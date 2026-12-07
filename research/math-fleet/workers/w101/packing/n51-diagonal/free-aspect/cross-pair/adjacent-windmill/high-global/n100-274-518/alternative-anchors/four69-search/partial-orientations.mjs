export function fitPartialOrders(side,labels,orders,initial,options={}) {
 const n=labels.length,limit=options.nodes??4000;
 let nodes=0;
 function axisData(axis,minimum){
   const pos=Array(n).fill(0),pred=Array(n).fill(-1);
   const g=orders[axis]; for(const u of g.order)for(const v of g.output[u])if(pos[u]+minimum[u]>pos[v]){
     pos[v]=pos[u]+minimum[u];pred[v]=u;
   }
   let end=-1,extent=0;for(let i=0;i<n;i++)if(pos[i]+minimum[i]>extent){extent=pos[i]+minimum[i];end=i;}
   const path=[];for(let u=end;u>=0;u=pred[u])path.push(u);
   return {pos,extent,path};
 }
 function check(t) {
   const w=labels.map((k,i)=>k+t[i]),h=labels.map((k,i)=>k+1-t[i]);
   const ax=[axisData(0,w),axisData(1,h)];
   if(ax[0].extent>side||ax[1].extent>side)return {failure:ax.map(({extent,path})=>({extent,path}))};
   const tiles=labels.map((k,i)=>[k,ax[0].pos[i],ax[1].pos[i],w[i],h[i]]);
   for(let i=0;i<n;i++)for(let j=0;j<i;j++){
     const [,x,y,w,h]=tiles[i],[,u,v,a,b]=tiles[j];if(!(x+w<=u||u+a<=x||y+h<=v||v+b<=y))throw Error("unordered tile pair");
   }return{tiles,extent:ax.map(v=>v.extent)};
 }
 const direct=check(initial);if(direct.tiles)return {status:"packing",nodes:0,...direct};
 const min=[axisData(0,labels),axisData(1,labels)];
 if(min.some(a=>a.extent>side))return{status:"minimum_path",nodes:0};
 function solve(t){
   if(++nodes>limit)return null;
   const low=[axisData(0,labels.map((k,i)=>k+(t[i]===1?1:0))),axisData(1,labels.map((k,i)=>k+(t[i]===0?1:0)))];
   if(low.some(a=>a.extent>side))return null;
   const full=t.map((b,i)=>b===-1?initial[i]:b),trial=check(full);
   if(trial.tiles)return trial;
   const forced=[];
   for(let axis=0;axis<2;axis++)if(low[axis].extent===side)for(const i of low[axis].path)if(t[i]===-1)forced.push([i,axis]);
   if(forced.length){
     const next=t.slice();for(const [i,v]of forced){if(next[i]!==-1&&next[i]!==v)return null;next[i]=v;}
     return solve(next);
   }
   const [d,r]=trial.failure.map((a,d)=>[d,a]).sort((a,b)=>b[1].extent-a[1].extent)[0];
   const choose=r.path.find(i=>t[i]===-1&&full[i]!==d);
   if(choose===undefined)return null;
   for(const v of [d,1-d]){const next=t.slice();next[choose]=v;const found=solve(next);if(found)return found;if(nodes>=limit)break;}
   return null;
 }
 const found=solve(Array(n).fill(-1));return found?{status:"packing",nodes,...found}:{status:nodes>=limit?"cap":"orientation_excluded",nodes};
}