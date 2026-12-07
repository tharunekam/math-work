function independentlyExcludePerfectMatchingSignatures(){
 const histograms=[];
 for(let a=0;a<=12;a++)for(let b=0;b<=12-a;b++)for(let c=0;c<=12-a-b;c++)for(let d=0;d<=12-a-b-c;d++){
   const e=12-a-b-c-d,h=[0,a,b,c,d,e];
   if(b+3*c+6*d+10*e!==88||a+2*b+3*c+4*d+5*e<48)continue;
   histograms.push(h);
 }
 const summaries=[];
 for(const h of histograms){
  const degrees=[1,2,3,4,5].filter(degree=>h[degree]>0),vertices=[];
  for(const d of degrees)for(let i=0;i<h[d];i++)vertices.push(d);
  function choices(targetDegree){
    const options=[];
    for(let a=0;a<=h[1];a++)for(let b=0;b<=h[2];b++)for(let c=0;c<=h[3];c++)
      for(let d=0;d<=h[4];d++)for(let e=0;e<=h[5];e++){
        const row=[0,a,b,c,d,e],total=a+b+c+d+e;
        if(row[targetDegree]>=h[targetDegree]||total<4||total+targetDegree>11)continue;
        if(targetDegree*(targetDegree-1)/2+b+2*c+3*d+4*e!==22)continue;
        options.push(degrees.map(degree=>row[degree]));
      }
    return options;
  }
  const byDegree=Object.fromEntries(degrees.map(d=>[d,choices(d)]));
  function reachable(useBlankCut){
   const target=degrees.map(d=>d*h[d]),started=degrees.map(()=>0);
   let frontier=new Map([["initial",started.concat(0)]]),peak=1;
   for(let u=0;u<vertices.length;u++){
    const d=vertices[u],same=degrees.indexOf(d),newBlock=u===0||vertices[u-1]!==d,next=new Map();
    for(const item of frontier.values())for(const c of byDegree[d]){
       const out=c.map((v,i)=>item[i]+v);
       if(out.some((v,i)=>v>target[i]))continue;
       const count=(newBlock?0:item.at(-1))+Number(c[same]===0);
       if(useBlankCut&&d>=3&&count>=4)continue;
       const row=out.concat(useBlankCut?count:0);next.set(row.join(","),row);
    }
    frontier=next;peak=Math.max(peak,frontier.size);
   }
   return {reaches_arc_totals:[...frontier.values()].some(item=>target.every((v,i)=>item[i]===v)),peak_states:peak};
  }
  summaries.push({histogram:h,without_blank_cut:reachable(false),with_blank_cut:reachable(true)});
 }
 if(summaries.some(record=>record.with_blank_cut.reaches_arc_totals))throw Error("unexpected matching-template signature");
 return {histograms:summaries.length,candidates:summaries,all_excluded:true};
}
module.exports=independentlyExcludePerfectMatchingSignatures;
