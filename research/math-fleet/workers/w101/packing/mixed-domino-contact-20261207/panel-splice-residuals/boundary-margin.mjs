export function findBoundaryMargin(keys,side,fillCap=2000){
 let margin=keys[0],history=[];const lower=new Set();
 function possible(W,T,run){
   const eligible=keys.filter(k=>k<=W),area=eligible.reduce((v,k)=>v+k*(k+1),0);
   if(area<W*T)return{pass:false,nodes:0,reason:"area"};
   const blocked=new Set(run.map(p=>p[0])),cells=new Uint8Array(W*T);
   for(const [,x,,w,h] of run)for(let y=0;y<Math.min(h,T);y++)cells.fill(1,y*W+x,y*W+x+w);
   let nodes=0,limit=false;
   function dfs(){if(nodes>=fillCap){limit=true;return false}nodes++;const at=cells.indexOf(0);if(at<0)return true;const x=at%W,y=(at-x)/W;
     for(const k of eligible)if(!blocked.has(k))for(let w=k;w<=k+1;w++){const h=2*k+1-w;if(x+w>W)continue;const stop=Math.min(T,y+h);let ok=true;for(let j=y;j<stop&&ok;j++)for(let i=x;i<x+w;i++)if(cells[j*W+i]){ok=false;break}if(!ok)continue;
       blocked.add(k);for(let j=y;j<stop;j++)cells.fill(1,j*W+x,j*W+x+w);let yes=dfs();for(let j=y;j<stop;j++)cells.fill(0,j*W+x,j*W+x+w);blocked.delete(k);if(yes)return true;if(limit)return false;}
     return false;
   }const yes=dfs();return{pass:yes||limit,nodes,reason:yes?"local packing":limit?"limit":"exhaustion"};
 }
 for(const T of keys.slice(1)){
   const active=keys.filter(k=>k>=margin&&k<T);
   if(active.length>5)break;
   let checked=0,nodes=0,save=null;const used=new Set(),run=[];
   function build(W){if(run.length&&W<=side){const result=possible(W,T,run);checked++;nodes+=result.nodes;if(result.pass){save={run:run.map(t=>t.slice()),reason:result.reason};return}}
     for(const k of active)if(!used.has(k))for(let w=k;w<=k+1;w++)if(W+w<=side){used.add(k);run.push([k,W,0,w,2*k+1-w]);build(W+w);run.pop();used.delete(k);if(save)return}
   }
   build(0);history.push({T,active,checked,nodes,survives:save});if(!save)margin=T;
 }
 return{margin,history};
}