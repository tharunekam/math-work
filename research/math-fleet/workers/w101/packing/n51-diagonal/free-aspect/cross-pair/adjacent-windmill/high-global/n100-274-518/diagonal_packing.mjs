/** Exact physical search in increasing x+y order. For each positive
 * diagonal start count, the uncovered cells of that diagonal determine
 * all lower-left positions, while orientations and labels remain free.
 * The four signed events maintain the exact coverage of future diagonals. */
function diagonalPacking(side,source,{nodeLimit=50000,first=0,last=Infinity,hints=[],fixed=[],gapFactory=null}={}) {
 const boxes=source.map(([id,w,h])=>({id,w,h,area:w*h})).sort((a,b)=>b.area-a.area||a.id-b.id);
 if(boxes.reduce((s,r)=>s+r.area,0)!==side*side||boxes.some(r=>r.w<1||r.h<1||r.w>side||r.h>side))throw Error('Invalid board');
 const end=2*side,need=new Int16Array(end+1),placed=[],used=boxes.map(()=>false);
 const gap=gapFactory?gapFactory(side,boxes):null;
 const tileBits=boxes.map((_,i)=>1n<<BigInt(i));
 let unusedMask=(1n<<BigInt(boxes.length))-1n, gapRejected=0;
 need[0]=1;need[side]=-2;need[end]=1;
 const startMoment=2*side**3-boxes.reduce((s,r)=>s+r.area*(r.w+r.h),0);
 let nodes=0,geometryRejects=0,eventRejects=0,ordinal=0,capped=false,solution=null,areaBest=0,closest=[];
 function update(r,t,sign){need[t]-=sign;need[t+r.w]+=sign;need[t+r.h]+=sign;need[t+r.w+r.h]-=sign;}
 function openCells(t) {
   const lo=Math.max(0,t-side+1),hi=Math.min(side-1,t),intervals=[];
   if(lo>hi)return [];
   for(const p of placed){const [id,x,y,w,h]=p,a=Math.max(lo,x,t-y-h+1),b=Math.min(hi,x+w-1,t-y);if(a<=b)intervals.push([a,b]);}
   intervals.sort((a,b)=>a[0]-b[0]);const out=[];let next=lo;
   for(const [a,b]of intervals){for(let x=next;x<a;x++)out.push(x);next=Math.max(next,b+1);}
   for(let x=next;x<=hi;x++)out.push(x);return out;
 }
 function fit(x,y,w,h) {
   return x+w<=side&&y+h<=side&&placed.every(p=>x+w<=p[1]||p[1]+p[3]<=x||y+h<=p[2]||p[2]+p[4]<=y);
 }
 function assign(t,xs,pidx,left,area,moment) {
   if(pidx===xs.length)return sweep(t+1,left,area,moment);
   const x=xs[pidx],y=t-x,opts=[];
   for(let i=0;i<boxes.length;i++)if(!used[i]){const r=boxes[i],dirs=r.w===r.h||placed.length===0?[[r.w,r.h]]:[[r.w,r.h],[r.h,r.w]];
     for(const [w,h]of dirs)if(fit(x,y,w,h))opts.push([i,w,h]);}
   if(!opts.length){geometryRejects++;return false;}
   if(hints.length)opts.sort((a,b)=>Number(hints.some(p=>p[0]===boxes[b[0]].id&&p[1]===x&&p[2]===y&&p[3]===b[1]))-Number(hints.some(p=>p[0]===boxes[a[0]].id&&p[1]===x&&p[2]===y&&p[3]===a[1])));
   for(const [i,w,h]of opts){if(placed.length===fixed.length){const rank=ordinal++;if(rank<first)continue;if(rank>=last)break;}
     const r=boxes[i];used[i]=true;unusedMask^=tileBits[i];placed.push([r.id,x,y,w,h]);update(r,t,1);
     if(assign(t,xs,pidx+1,left-1,area-r.area,moment-2*r.area*t))return true;
     update(r,t,-1);placed.pop();used[i]=false;unusedMask^=tileBits[i];if(capped)return false;
   }return false;
 }
 function sweep(t,left,area,moment) {
   if(++nodes>nodeLimit){capped=true;return false;}
   const covered=side*side-area;if(covered>areaBest){areaBest=covered;closest=placed.map(p=>p.slice());}
   while(t<=end&&!need[t])t++;if(t>end){if(left===0){solution=placed.map(p=>p.slice());return true;}return false;}
   if(!left||need[t]<0||need[t]>left||moment<2*area*t){eventRejects++;return false;}
   let pos=0;for(let j=t;j<=end;j++)if(need[j]>0)pos+=need[j];if(pos>2*left){eventRejects++;return false;}
   if(gap&&!gap(unusedMask,placed)){gapRejected++;return false;}
   const cells=openCells(t);if(cells.length!==need[t])throw Error('Inconsistent second difference');
   return assign(t,cells,0,left,area,moment);
 }
 let initialArea=side*side,initialMoment=startMoment;
 for(const p of fixed) {
   const [id,x,y,w,h]=p,index=boxes.findIndex(r=>r.id===id),r=boxes[index];
   if(!r||used[index]||!Number.isInteger(x)||!Number.isInteger(y)||x<0||y<0||
     !((r.w===w&&r.h===h)||(r.w===h&&r.h===w))||!fit(x,y,w,h))
     throw Error('Invalid prescribed rectangle placement');
   placed.push(p.slice());used[index]=true;unusedMask^=tileBits[index];update(r,x+y,1);
   initialArea-=r.area;initialMoment-=2*r.area*(x+y);
 }
 sweep(0,boxes.length-fixed.length,initialArea,initialMoment);
 return {fixed:fixed.length,status:solution?'witness':capped?'partial':'exhausted-range',nodes,geometryRejects,eventRejects,gapRejected,first,last:Number.isFinite(last)?last:null,next:ordinal-(capped||solution?1:0),areaBest,closest,solution};
}
export {diagonalPacking};