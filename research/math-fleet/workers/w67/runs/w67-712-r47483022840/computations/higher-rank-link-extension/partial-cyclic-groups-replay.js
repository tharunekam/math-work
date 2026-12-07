function replay(){
  const range=n=>Array.from({length:n},(_,i)=>i);
  const choose=(a,k)=>{if(k<0||k>a.length)return [];if(k===0)return [[]];return a.flatMap((v,i)=>choose(a.slice(i+1),k-1).map(t=>[v,...t]));};
  const tuples=(lists)=>lists.reduce((a,b)=>a.flatMap(x=>b.map(y=>[...x,y])),[[]]);
  const esp=(w,b)=>{const z=Array(b+1).fill(0);z[0]=1;for(const v of w)for(let j=b;j>0;j--)z[j]+=v*z[j-1];return z[b];};
  let cases=0, labelAssignments=0, outsideSubsets=0, rank5=[];
  for(let h=2;h<=4;h++)for(let L=2;L<=4;L++)for(let a=2;a<=Math.min(3,L);a++)
  for(let H=0;H<=1;H++)for(let high=0;high<=1;high++)for(let low=0;low<=1;low++){
    const q=(h-1)*L+high+low, c=h-1+high, n=q*H+c+1;
    if(c>=q||n<h)continue;
    const weights=[...Array((h-1)*L).fill(H),...Array(high).fill(H+1),...Array(low).fill(H)];
    const outside=weights.flatMap((w,v)=>Array(w).fill(v));
    if(outside.length!==n-h)throw Error("outside size");
    for(let j=2;j<=h;j++)for(let u=0;u<=Math.min(1,h-j);u++)for(let b=0;b<=Math.min(2,n-h);b++){
      const r=j*a+u+b,k=q+a+1;
      if(r>=k||r>n)continue;
      let total=0;
      for(const I of choose(range(h),j))for(const J of choose(range(h).filter(x=>!I.includes(x)),u)){
        const K=[...I,...J];
        for(const A of tuples(K.map(x=>choose(range(L),I.includes(x)?a:1)))){
          const occupied=new Map(K.map((x,i)=>[x,A[i]]));
          const safe=weights.map((w,v)=>{
            if(v>=(h-1)*L)return w;
            const d=1+Math.floor(v/L),l=v%L;
            return I.some(i=>(occupied.get((i+d)%h)||[]).includes(l))?0:w;
          });
          const expected=esp(safe,b);
          let actual=0;
          for(const T of choose(range(outside.length),b)){
            outsideSubsets++;
            if(I.every(i=>{
              const ts=[...T.map(x=>outside[x]),...K.filter(x=>x!==i).flatMap(x=>occupied.get(x).map(l=>(((x-i+h)%h)-1)*L+l))];
              return new Set(ts).size===ts.length;
            }))actual++;
          }
          if(expected!==actual)throw Error(JSON.stringify({h,L,a,H,high,low,I,J,A,b,expected,actual}));
          labelAssignments++;total+=expected;
        }
      }
      cases++;
      if(h===3&&L===3&&a===2&&H===1&&high===0&&low===0&&j===2&&r===5)rank5.push({n,k,j,u,b,total,denominator:L**(j*a+u)});
    }
  }
  // Explicit independent physical edge check on a small grouped model.
  const h=3,L=2,a=2,H=1,q=5,n=8,t=2,r=5;
  const outside=[0,1,2,3,4];
  const vertices=range(n*t);
  function typ(i,v){const x=Math.floor(v/t),l=v%t;if(x<h)return (((x-i+h)%h)-1)*L+l;return outside[x-h];}
  let edgeCount=0, inner=0, outer=0;
  for(const e of choose(vertices,r)){
    const counts=range(n).map(x=>e.filter(v=>Math.floor(v/t)===x).length);
    const I=range(n).filter(x=>counts[x]===a);
    if(I.length!==2||I.some(x=>x>=h)||counts.some(x=>x>2))continue;
    if(!I.every(i=>{const z=e.filter(v=>Math.floor(v/t)!==i).map(v=>typ(i,v));return z.length===new Set(z).size;}))continue;
    edgeCount++;if(counts.slice(0,h).includes(1))inner++;else outer++;
  }
  if(edgeCount!==12||inner!==6||outer!==6)throw Error(JSON.stringify({edgeCount,inner,outer}));
  if(rank5.length!==2||rank5.find(x=>x.u===0).total!==54||rank5.find(x=>x.u===1).total!==81)throw Error(JSON.stringify(rank5));
  return {cases,labelAssignments,outsideSubsets,rank5,physical:{n,t,r,h,L,edgeCount,inner,outer},status:"passed"};
}
console.log(JSON.stringify(replay(), null, 2));
