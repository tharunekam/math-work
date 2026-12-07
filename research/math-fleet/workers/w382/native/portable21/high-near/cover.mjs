/** Cover all free ten-site near masks by chosen feasible footprints. */
export function coverTen(positive) {
  const limit=1<<22, table=new Int32Array(limit);
  const hits=positive.map(()=>[]), rows=[], incidence=[];
  for(let i=0;i<positive.length;i++)table[positive[i][0]]=i+1;
  for(let m=1023;m<limit;){
    let good=true;for(let d=1;3*d<22;d++)if(m&(m>>>d)&(m>>>(2*d))&(m>>>(3*d))){good=false;break;}
    if(good){
      const row=rows.length, members=[];
      for(let q=m;q;q=(q-1)&m){const id=table[q]-1;if(id>=0){members.push(id);hits[id].push(row);}}
      if(!members.length)throw Error('unrouted ten-word '+m);
      rows.push(m);incidence.push(members);
    }
    const bit=m&-m,next=m+bit;m=next+Math.floor(((next^m)/bit)/4);
  }
  const score=hits.map(a=>a.length),seen=new Uint8Array(rows.length),chosen=[];
  let left=rows.length;
  while(left){
    let best=0;for(let j=1;j<score.length;j++)if(score[j]>score[best])best=j;
    if(!score[best])throw Error('stalled');
    chosen.push({mask:positive[best][0],word:positive[best][1],newCases:score[best]});
    for(const ix of hits[best]){if(seen[ix])continue;seen[ix]=1;left--;for(const id of incidence[ix])score[id]--;}
  }
  const frequency=rows.reduce((d,m,i)=>{const k=incidence[i].length;d[k]=(d[k]??0)+1;return d;},{});
  return {rows:rows.length,positiveUsed:chosen.length,chosen,frequency};
}