function enumerateDegreeSkeletonsA(){
  function pop(mask){let n=0;for(;mask;mask&=mask-1)n++;return n;}
  function* combinations(n,k,start=0,prefix=[]){
    if(k===0){yield prefix;return;}
    for(let i=start;i<=n-k;i++)yield* combinations(n,k-1,i+1,prefix.concat(i));
  }
  function permutations(words){
    if(words.length===0)return [[]];
    return words.flatMap((v,i)=>permutations(words.filter((_,j)=>j!==i)).map(tail=>[v,...tail]));
  }
  const qArcs=[];
  for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)qArcs.push([i,j]);
  const qGraphs=[];
  for(let code=0;code<729;code++){
    let remain=code;const rows=[0,0,0,0],indeg=[0,0,0,0];
    for(const [x,y]of qArcs){const state=remain%3;remain=Math.floor(remain/3);if(state===1){rows[x]|=1<<y;indeg[y]++;}if(state===2){rows[y]|=1<<x;indeg[x]++;}}
    if(rows.some(Boolean)&&indeg.every(d=>d%2===0))qGraphs.push(rows);
  }
  const isos=[],P=[6,7,8,9,10,11];
  for(let iC=0;iC<=2;iC++)for(let iQ=0;iQ<=3-iC;iQ++){
    const iP=3-iC-iQ;
    const iso=Array(12).fill(false);
    for(let j=0;j<iC;j++)iso[j]=true;
    for(let j=0;j<iQ;j++)iso[2+j]=true;
    for(let j=0;j<iP;j++)iso[6+j]=true;
    const isoQ=[0,1,2,3].filter(j=>iso[2+j]),supportQ=[0,1,2,3].filter(j=>!iso[2+j]);
    const qPermutations=permutations(isoQ).flatMap(left=>permutations(supportQ).map(right=>left.concat(right)));
    const cPermutations=iso[0]===iso[1]?[[0,1],[1,0]]:[[0,1]];
    const pClasses=[P.filter(v=>iso[v]),P.filter(v=>!iso[v])];
    const canonical=new Set(),samples=[];let raw=0,ordinaryPool=0,matrices=0;
    const t=Array(6).fill(0),r=Array(6).fill(0);
    const d=[3,3,4,4,4,4,5,5,5,5,5,5];
    for(const qLocal of qGraphs){
      for(let cc=0;cc<3;cc++){
        const rows=[cc===1?2:0,cc===2?1:0,...qLocal.map(mask=>mask<<2)];
        function setCross(index){
          if(index<8){
            const c=Math.floor(index/4),q=2+index%4;
            setCross(index+1);
            rows[c]|=1<<q;setCross(index+1);rows[c]^=1<<q;
            rows[q]|=1<<c;setCross(index+1);rows[q]^=1<<c;
            return;
          }
          const pIncoming=[],pOutgoing=[];
          for(let v=0;v<6;v++){
            let weight=0;
            for(let u=0;u<6;u++)if(rows[u]>>v&1)weight+=d[u]-1;
            const f=iso[v]?24:22,remaining=f-d[v]*(d[v]-1)/2-weight;
            if(remaining<0||remaining%4!==0)return;
            const b=remaining/4,a=d[v]-pop(rows[v]);
            if(a<0||b>6||a+b>6)return;
            pIncoming.push(b);pOutgoing.push(a);
          }
          const pTotalIn=30-pIncoming.reduce((a,b)=>a+b,0);
          if(pTotalIn<0||pTotalIn>15)return;
          let possiblePWeight=0;
          for(let v=0;v<6;v++)possiblePWeight+=(d[v]-1)*pOutgoing[v];
          const requiredPWeight=P.reduce((s,v)=>s+(iso[v]?24:22)-10,0)-4*pTotalIn;
          if(possiblePWeight!==requiredPWeight)throw Error("weight conservation");
          raw++;
          const serial=rows.map((word,v)=>word|(pOutgoing[v]<<6)|(pIncoming[v]<<9)).join(",");
          const candidates=[];
          for(const cp of cPermutations)for(const qp of qPermutations){
            const perm=cp.concat(qp.map(v=>v+2)),labels=Array(6);
            for(let v=0;v<6;v++)labels[perm[v]]=v;
            const words=perm.map(v=>{
              let mask=0;for(let w=0;w<6;w++)if(rows[v]>>w&1)mask|=1<<labels[w];
              return mask;
            });
            candidates.push(words.join(","));
          }
          const key=candidates.sort()[0];canonical.add(key);
        }
        setCross(0);
      }
    }
    isos.push({isolates:[iC,iQ,iP],raw,canonical:canonical.size,representatives:[...canonical]});
  }
  return {histogram:[0,0,0,2,4,6],q_graphs:qGraphs.length,isolates:isos};
}
module.exports=enumerateDegreeSkeletonsA;
