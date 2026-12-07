import {replayFast} from '../packed-images/reader.mjs';
export function measureBundles(bytes,count,encoding){
 let legacyCalls=0,fastCalls=0,zeroSkips=0;
 const needs=[0,0,0,0];
 const verified=replayFast(bytes,count,encoding,{classes(groups,need){
   needs[need]++;
   function countCalls(index,remaining,stopAtZero){
     if(stopAtZero)fastCalls++;else legacyCalls++;
     if(index===groups.length)return;
     if(stopAtZero&&remaining===0){zeroSkips++;return;}
     for(let take=0;take<=Math.min(remaining,groups[index].length);take++)countCalls(index+1,remaining-take,stopAtZero);
   }
   countCalls(0,need,false);
   countCalls(0,need,true);
 }});
 return {legacyCalls,fastCalls,zeroSkips,needs,verified};
}
