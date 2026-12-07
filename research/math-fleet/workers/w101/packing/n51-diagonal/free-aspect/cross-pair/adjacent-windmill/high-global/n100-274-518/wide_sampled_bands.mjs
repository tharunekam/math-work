/** The sampled-line necessary test with two unsigned mask words.
 * Each raw label has one bit; lines in either orientation share that same bit. */
function wideBandPatterns(labels,maxWidth) {
 if(labels.length>52)throw Error('The two-word representation supports up to 52 labels');
 const low=Array.from({length:maxWidth+1},()=>[]),high=Array.from({length:maxWidth+1},()=>[]);
 function enumerate(first,sum,count,lo,hi) {
  if(count)for(let w=sum;w<=Math.min(maxWidth,sum+count);w++){low[w].push(lo);high[w].push(hi);}
  for(let i=first;i<labels.length;i++)if(sum+labels[i]<=maxWidth){
    enumerate(i+1,sum+labels[i],count+1,i<26?lo|(1<<i):lo,i>=26?hi|(1<<(i-26)):hi);
  }
 }
 enumerate(0,0,0,0,0);
 return low.map((a,w)=>[Uint32Array.from(a),Uint32Array.from(high[w])]);
}
function wideSampledBands(patterns,widths,multiplicities,limit=Infinity) {
 const groups=new Map();for(let i=0;i<widths.length;i++)if(widths[i])groups.set(widths[i],(groups.get(widths[i])||0)+multiplicities[i]);
 const state=[...groups].map(([width,need])=>({width,need,start:0})),trace=[];
 let nodes=0,capped=false;
 function search(lo,hi) {
  if(++nodes>limit){capped=true;return false;}
  let pick=null,options=null,ratio=Infinity;
  for(const g of state)if(g.need){
   const [a,b]=patterns[g.width],cs=[];
   for(let i=g.start;i<a.length;i++)if(!(a[i]&lo)&&!(b[i]&hi))cs.push(i);
   if(cs.length<g.need)return false;
   if(cs.length/g.need<ratio){pick=g;options=cs;ratio=cs.length/g.need;}
  }
  if(!pick)return true;
  const [a,b]=patterns[pick.width],old=pick.start;pick.need--;
  for(const idx of options){pick.start=idx+1;trace.push([pick.width,a[idx],b[idx]]);
   if(search(lo|a[idx],hi|b[idx]))return true;trace.pop();if(capped)break;}
  pick.need++;pick.start=old;return false;
 }
 const found=search(0,0);return {status:found?'possible':capped?'partial':'excluded',nodes,trace:found?trace:null};
}
export {wideBandPatterns,wideSampledBands};