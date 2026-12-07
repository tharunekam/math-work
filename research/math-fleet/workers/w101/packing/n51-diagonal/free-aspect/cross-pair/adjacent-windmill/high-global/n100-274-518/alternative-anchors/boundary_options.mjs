/** Count the unrestricted oriented first boundary in each of the four
 * available scan directions. This controls search order only. Counts saturate
 * at a fixed ceiling, which preserves all low counts.
 */
export function boundaryOptions(sizes,word,ceiling=1000000){
 const labels=[];for(let m=BigInt('0x'+word);m;m&=m-1n)labels.push((m&-m).toString(2).length);
 const out=[];
 for(let hole=0;hole<2;hole++){
   const sorted=sizes[hole].slice().sort((a,b)=>a-b);
   for(const swap of [false,true]){
     const [W,H]=swap?sorted.slice().reverse():sorted;if(swap&&W===H)continue;
     const dp=new Float64Array(W+1);dp[0]=1;
     for(const k of labels){
       const widths=[];if(k<=W&&k+1<=H)widths.push(k);if(k+1<=W&&k<=H)widths.push(k+1);
       if(!widths.length)continue;
       for(let t=W;t>=widths[0];t--){let v=dp[t];for(const w of widths)if(w<=t)v+=dp[t-w];dp[t]=Math.min(ceiling,v);}
     }
     out.push({hole,swap,width:W,height:H,ways:dp[W]});
   }
 }
 return out.sort((a,b)=>a.ways-b.ways||a.width-b.width);
}
