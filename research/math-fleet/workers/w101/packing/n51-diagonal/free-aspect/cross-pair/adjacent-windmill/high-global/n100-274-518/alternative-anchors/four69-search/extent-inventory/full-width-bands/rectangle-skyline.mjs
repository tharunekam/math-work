export function skylineOblongs(labels,width,options={}){
 const n=labels.length;let state=options.seed??433;
 function rand(){state=(Math.imul(state,1664525)+1013904223)>>>0;return state/4294967296;}
 function pack(order,style){
  const height=new Uint16Array(width),placed=[];let top=0;
  for(const k of order){
   const breaks=[0];for(let i=1;i<width;i++)if(height[i]!==height[i-1])breaks.push(i);breaks.push(width);
   const prefix=new Int32Array(width+1);for(let i=0;i<width;i++)prefix[i+1]=prefix[i]+height[i];
   let best=Infinity,bestPose=null;
   for(const [w,h]of [[k,k+1],[k+1,k]]){
    const candidates=new Set();for(const v of breaks){if(v+w<=width)candidates.add(v);if(v>=w)candidates.add(v-w);}
    for(const x of candidates){
     let y=0;for(let q=x;q<x+w;q++)y=Math.max(y,height[q]);
     const lost=w*y-(prefix[x+w]-prefix[x]),left=x>0?height[x-1]:y+h,right=x+w<width?height[x+w]:y+h;
     const impact=Math.max(0,y+h-top),edge=Math.abs(y+h-left)+Math.abs(y+h-right)-Math.abs(y-left)-Math.abs(y-right);
     const score=lost+style.level*y+style.top*impact+style.rough*edge+style.jitter*rand();
     if(score<best){best=score;bestPose=[k,x,y,w,h];}
    }
   }
   if(!bestPose)throw Error("no skyline placement");
   placed.push(bestPose);const [,x,y,w,h]=bestPose;for(let c=x;c<x+w;c++)height[c]=y+h;top=Math.max(top,y+h);
  }
  return {board:placed,extents:[width,top],waste:width*top-placed.reduce((s,t)=>s+t[3]*t[4],0)};
 }
 let best=null,prior=[],bestSeq=null;
 for(let trial=0;trial<(options.trials??500);trial++){
  let order;
  if(bestSeq&&rand()<.65){order=bestSeq.slice();const moves=1+((rand()*7)|0);for(let i=0;i<moves;i++){const a=(rand()*n)|0,b=(rand()*n)|0;[order[a],order[b]]=[order[b],order[a]];}}
  else {const bias=4+rand()*36;order=labels.map(k=>[k,k+bias*rand()]).sort((a,b)=>b[1]-a[1]).map(t=>t[0]);}
  const style={level:.1+rand()*3.5,top:1+rand()*12,rough:rand()*5,jitter:rand()*6};
  const result=pack(order,style);
  if(!best||result.extents[1]<best.extents[1]){best=result;bestSeq=order;prior.push([trial,result.extents[1]]);}
 }
 return{...best,bestOrder:bestSeq,improvements:prior,seed:options.seed??433,trials:options.trials??500};
}