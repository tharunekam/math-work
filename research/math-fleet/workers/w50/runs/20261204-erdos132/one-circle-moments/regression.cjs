function audit(){
  const metric=([a,b],[x,y])=>(a-x)**2+(b-y)**2;
  const tri=([a,b],[x,y])=>(a-x)**2+(a-x)*(b-y)+(b-y)**2;
  const sorted=a=>a.slice().sort((x,y)=>x-y);
  const same=(a,b)=>a.length===b.length&&a.every((v,i)=>v===b[i]);
  const check=(p,s)=>{if(!p)throw Error(s);};
  const C=[[-2,-1],[-2,1],[2,-1],[2,1]], v=[2,-3];
  const all=C.map(a=>sorted(C.map(x=>metric(a,x))));
  const test=sorted(C.map(x=>metric(v,x)));
  check(all.every(row=>same(row,[0,4,16,20]))&&same(test,[4,16,20,32]),"four point sharpness");
  const T=[[0,0],[1,0],[0,1],[10,3],[11,3],[10,4]], w=[1,-1], A=[...T,w];
  const freq=new Map();for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++){
    const d=tri(A[i],A[j]);freq.set(d,(freq.get(d)||0)+1);
  }
  const popular=[...freq.entries()].filter(([,k])=>k>A.length);
  check(popular.length===1&&popular[0][0]===1&&popular[0][1]===8,"noncircular strong example frequency");
  check(A.every(a=>T.filter(x=>tri(a,x)===1).length===2),"six internal sites plus outsider each see exactly two");
  const positions=Array.from({length:16},(_,i)=>[i%4,Math.floor(i/4)]);
  let candidates=0, outsideRows=0, subsets=0;
  for(let mask=0;mask<65536;mask++){
    const B=positions.filter((_,i)=>(mask>>i)&1);
    if(B.length<5)continue;
    subsets++;
    const sortedBase=sorted(B.map(x=>metric(B[0],x)));
    if(!B.every(b=>same(sortedBase,sorted(B.map(x=>metric(b,x))))))continue;
    candidates++;
    for(let X=-3;X<=6;X++)for(let Y=-3;Y<=6;Y++){
      const P=[X,Y];if(B.some(q=>metric(q,P)===0))continue;
      outsideRows++;
      const row=sorted(B.map(x=>metric(P,x)));
      for(let i=0;i<row.length;i++){
        const attempt=row.slice();attempt[i]=0;attempt.sort((a,b)=>a-b);
        check(!same(attempt,sortedBase),"forbidden one-entry replacement");
      }
    }
  }
  return {exactSharpAtFour:{C,v,baseSquared:all[0],outsiderSquared:test},
     noncircularExample:{C:T,v:w,metric:"x²+xy+y²",frequent:popular,rareLabelCount:freq.size-popular.length},
     completeFourByFourGrid:{pointSetsAtLeastFive:subsets,allBaseRowsEqual:candidates,outsideRows}};
}

console.log(JSON.stringify(audit(),null,2));
