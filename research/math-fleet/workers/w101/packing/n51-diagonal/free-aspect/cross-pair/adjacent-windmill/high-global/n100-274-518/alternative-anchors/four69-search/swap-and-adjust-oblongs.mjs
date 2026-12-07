export function optimizeSwaps(side,source,options={}) {
 const p=source.map(t=>t.slice()),n=p.length,maxDiff=options.maxDiff??20;
 const weights=options.weights??Array.from({length:n},()=>Array(n).fill(1));
 function collision(a,b){const w=Math.min(a[1]+a[3],b[1]+b[3])-Math.max(a[1],b[1]);if(w<=0)return 0;
  const h=Math.min(a[2]+a[4],b[2]+b[4])-Math.max(a[2],b[2]);return h>0?w*h:0;}
 function placements(target,k){
  const out=[],seen=new Set();
  for(const [w,h]of [[k,k+1],[k+1,k]])for(const fx of [0,.5,1])for(const fy of [0,.5,1]){
    const x=Math.max(0,Math.min(side-w,Math.round(target[1]+fx*(target[3]-w)))),y=Math.max(0,Math.min(side-h,Math.round(target[2]+fy*(target[4]-h))));
    const key=(x*(side+1)+y)*2+(w===k?0:1);if(seen.has(key))continue;
    seen.add(key);out.push([k,x,y,w,h]);
  }return out;
 }
 function allCosts(){const cost=Array(n).fill(0);let total=0,raw=0;
 for(let i=0;i<n;i++)for(let j=0;j<i;j++){const x=collision(p[i],p[j]);const w=x*weights[i][j];cost[i]+=w;cost[j]+=w;total+=w;raw+=x;}return{cost,total,raw};}
 const initial=allCosts(),moves=[];let evaluations=0;
 for(let pass=0;pass<(options.passes??8);pass++){
  const current=allCosts();let winner=null;
  for(let i=0;i<n;i++)for(let j=0;j<i;j++){
   const a=p[i],b=p[j];if(Math.abs(a[0]-b[0])>maxDiff)continue;
   const base=current.cost[i]+current.cost[j]-collision(a,b)*weights[i][j];if(!base)continue;
   function candidates(k,slot,other){
    const rows=[];for(const u of placements(p[slot],k)){
     let value=0;for(let h=0;h<n&&value<base;h++)if(h!==slot&&h!==other)value+=collision(u,p[h])*weights[slot][h];
     if(value<base)rows.push([value,u]);
    }return rows.sort((x,y)=>x[0]-y[0]);
   }
   const left=candidates(b[0],i,j);if(!left.length)continue;
   const right=candidates(a[0],j,i);
   for(const [v,u]of left)for(const [w,t]of right){
    if(v+w>=base+(winner?.delta??0))break;evaluations++;
    const delta=v+w+weights[i][j]*collision(u,t)-base;
    if(delta<(winner?.delta??0))winner={i,j,u,t,delta,old:[a[0],b[0]]};
   }
  }
  if(!winner)break;
  const {i,j,u,t,delta}=winner;p[i]=u;p[j]=t;moves.push({i,j,labels:winner.old,delta});
  if(allCosts().total!==current.total+delta)throw Error("swap energy mismatch");
 }
 const final=allCosts();return{tiles:p,initial:initial.raw,final:final.raw,energy:final.total,moves,evaluations};
}