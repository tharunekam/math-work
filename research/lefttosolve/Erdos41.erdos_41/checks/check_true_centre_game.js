function run() {
  const parents=[
    [0,1,4,26,38,83,126,300,393,546,769,1007,1297,1566,3313,3722,5090,5665,7016],
    [0,6,14,23,47,68,120,252,324,540,941,1556,2027,2723,3128,3746,4860,5586,6582,7826],
    [0,3,8,26,43,107,161,267,568,601,1071,1464,1810,2646,3333,3767,4543,5415,6610,7722]
  ];
  let oneScale=0,servingCentres=0,expandedWitnesses=0,roundedFamilies=0,terminalChecks=0;
  for(const row of parents){
    const sums=new Set();
    for(let i=0;i<row.length;++i)for(let j=i;j<row.length;++j)for(let k=j;k<row.length;++k){
      const x=row[i]+row[j]+row[k]; if(sums.has(x))throw Error("nongenuine parent");sums.add(x);
    }
    const top=row[row.length-1],lo=-160,hi=top+160;
    const measure=Array.from({length:hi-lo+1},(_,i)=>1+(i*17+5)%7);
    const cdf=[0];for(const weight of measure)cdf.push(cdf[cdf.length-1]+weight);
    const mass=(a,b)=>cdf[Math.min(hi,b)-lo+1]-cdf[Math.max(lo,a)-lo];
    const occupancy=(y,h)=>row.reduce((n,x)=>n+Number(Math.abs(y-x)<=h),0);
    const active=[];
    for(let h=1;h<=128;h+=3)for(let m=2;m<=6;++m){
      const Y=[];for(let y=-h;y<=top+h;++y)if(occupancy(y,h)>=m)Y.push(y);
      const C=[];
      for(const y of Y)if(!C.length||y>C[C.length-1]+2*h)C.push(y);
      if((m-1)*C.length*m*(m-1)/2 > 2*(4*h+1))throw Error("actual B3 block count");
      for(const y of Y)if(!C.some(z=>z<=y&&y<=z+2*h))throw Error("one-sided cover");
      for(const z of C)for(let t=z;t<=z+2*h;++t){
        if(occupancy(t,3*h)<m)throw Error("enlarged service");++expandedWitnesses;
      }
      ++oneScale;servingCentres+=Y.length;
      if(Y.length)active.push({h,m,C,pay:Y.reduce((sum,y)=>sum+mass(y,y),0)});
    }
    for(let i=0;i<active.length;i+=5){
      const group=active.slice(i,i+5),g=Math.min(...group.map(x=>x.pay));
      const d=Math.max(...group.map(x=>x.C.length));
      const intervals=group.flatMap(x=>x.C.map(z=>[z,z+2*x.h])).filter(([a,b])=>d*mass(a,b)>=g).sort((a,b)=>a[1]-b[1]);
      const T=[];
      for(const [a,b] of intervals)if(!T.length||T[T.length-1]<a)T.push(b);
      if(g*T.length>d*cdf[cdf.length-1])throw Error("dual budget");
      for(const x of group){
        if(!T.some(t=>occupancy(t,3*x.h)>=x.m))throw Error("actual rounded endpoint");
        ++terminalChecks;
      }
      ++roundedFamilies;
    }
  }
  return {trueParents:parents.length,oneScale,servingCentres,expandedWitnesses,roundedFamilies,terminalChecks};
}

console.log(JSON.stringify(run(),null,2));
