function run() {
  const rows=[[0,1,4,26,38,83,126,300,393,546,769,1007,1297,1566,3313,3722,5090,5665,7016],
    [0,6,14,23,47,68,120,252,324,540,941,1556,2027,2723,3128,3746,4860,5586,6582,7826],
    [0,3,8,26,43,107,161,267,568,601,1071,1464,1810,2646,3333,3767,4543,5415,6610,7722]];
  let cellIdentities=0,prefixIdentities=0,thresholdScans=0;
  for(const A of rows)for(let T=1;T<=512;++T){
    const moved=A.map(a=>a+T-1),n=[0];let total=0;
    for(let i=1;i<=64;++i){
      const original=A.filter(a=>(i-1)*T<a&&a<=i*T).length;
      if(original!==moved.filter(a=>Math.floor(a/T)===i).length)throw Error("shifted cell");
      ++cellIdentities;n.push(original);total+=original;
      if(total!==A.filter(a=>1<=a&&a<=i*T).length)throw Error("positive prefix");
      ++prefixIdentities;
    }
    let budget=0;
    for(let r=1;r<=32;r*=2)for(let k=1;k<=A.length;++k){
      const excess=Math.max(0,n.slice(1,2*r+1).filter(z=>z>=k).length-r);
      budget+=(k**3-(k-1)**3)*(3*excess**2-excess);++thresholdScans;
    }
    if(budget>4*(3*T-2))throw Error("original physical occupancy budget");
  }
  return {cellIdentities,prefixIdentities,thresholdScans};
}

console.log(JSON.stringify(run(),null,2));
