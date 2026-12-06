import {eventsFrom} from '../../../../../resume_oblong_events.mjs';
import {bottomAt,rowOrders} from './row_orders.mjs';
import {earlyWidths} from './early_widths.mjs';
import {completeEdgeExtension} from './complete_edge.mjs';
import {fixedFrameEvents} from '../../high-global/n100-274-518/fixed_frame_events.mjs';

/** Select unfinished oriented first rows, reconstruct physically ordered lower
 * strips, and use all extracted coordinates as hard anchors for a full square.
 * This is a constructive portfolio. No global exclusion follows from a cap. */
export function resumeStrips(c,from,total,ops,{samples=400,perRow=90,seed=873415,
    depth=Math.floor(c.side*0.42),orders=14,stripNodes=600,finishNodes=40000}={}) {
 const side=c.side,m=BigInt('0x'+c.remaining),ks=[];
 for(let k=1,v=m;v;v>>=1n,k++)if(v&1n)ks.push(k);
 let state=seed;
 function rand(n){state=(Math.imul(state,1664525)+1013904223)>>>0;return Math.floor(state/2**32*n);}
 const picked=new Set(),want=Math.min(samples,total-from);
 while(picked.size<want)picked.add(from+rand(total-from));
 const ranks=[...picked].sort((a,b)=>a-b);
 const s=ops.eventsFrom(side,side,c.remaining,Infinity,from,total-from,ranks,perRow,null,ops.earlyWidths);
 if(s.solution)return {case:c,status:'witness',solution:s.solution};
 const strips=[],summary={rows:ranks.length,active:s.unfinished.length,stripOrders:0,
    stripNodes:0,deepest:0,physical:0,completionNodes:0,excludedStrips:0,openStrips:0};
 for(const r of s.unfinished){
   const row=ops.bottomAt(side,ks,r).row;
   const strip=ops.rowOrders(side,ks,row,ops.edge,{orderLimit:orders,nodeLimit:stripNodes,depth});
   summary.stripOrders+=strip.tested;summary.stripNodes+=strip.states;summary.deepest=Math.max(summary.deepest,strip.deepest);
   if(!strip.hit)continue;
   summary.physical++;const ids=new Set(strip.hit.map(p=>p[0])),remaining=ks.filter(k=>!ids.has(k));
   const res=remaining.length?ops.fixed(side,strip.hit,remaining.map(k=>[k,k,k+1]),{eventLimit:finishNodes}):{status:'witness',solution:strip.hit,states:0};
   summary.completionNodes+=res.states;
   if(res.status==='excluded')summary.excludedStrips++;else if(res.status==='partial')summary.openStrips++;
   strips.push({rank:r,edge:row,coordinates:strip.hit,result:res});
   if(res.solution)return {case:c,status:'witness',solution:res.solution,summary,strips};
 }
 return {case:c,from,total,seed,samples,perRow,depth,orders,stripNodes,finishNodes,summary,strips,status:'sampled'};
}
export const stripOps={eventsFrom,bottomAt,rowOrders,earlyWidths,fixed:fixedFrameEvents,edge:(side,edge,labels,depth,opts)=>completeEdgeExtension(side,edge,labels,depth,{...opts,requireCompletable:true})};
