function run(){
  const parents=[[0,1,4,26,38,83,126,300,393,546,769,1007,1297,1566,3313,3722,5090,5665,7016],
    [0,6,14,23,47,68,120,252,324,540,941,1556,2027,2723,3128,3746,4860,5586,6582,7826],
    [0,3,8,26,43,107,161,267,568,601,1071,1464,1810,2646,3333,3767,4543,5415,6610,7722]];
  let ledgers=0,selectedHorizons=0,activeLedgers=0,positiveEnergyRows=0,maxSimultaneous=0;
  for(const A of parents)for(let T=1;T<=512;++T){
    const sizes=Array.from({length:512},(_,j)=>A.filter(a=>j*T<a&&a<=(j+1)*T).length);
    const stats=[];
    for(let r=1;r<=256;r*=2){
      const prefix=sizes.slice(0,2*r), count=prefix.reduce((x,y)=>x+y,0);
      let energy=0;
      for(let k=1;k<=Math.max(...prefix);++k){
        const ex=Math.max(0,prefix.filter(n=>n>=k).length-r);energy+=(k**3-(k-1)**3)*(3*ex*ex-ex);
      }
      if(energy)++positiveEnergyRows;
      stats.push({r,count,energy});
    }
    for(const p of [1,2,4,8,16,32,64,128])for(const C of [1,2,4,8,16,32,64,128]){
      const good=stats.filter(q=>2*q.r*T<=p*q.count**3&&q.count**3<=C*q.r*q.energy);
      if(good.length*2*T>p*C*4*(3*T-2)||good.length>=6*p*C)throw Error("incompatible prefix ledger");
      ++ledgers;selectedHorizons+=good.length;if(good.length)++activeLedgers;
      maxSimultaneous=Math.max(maxSimultaneous,good.length);
    }
  }
  return {ledgers,selectedHorizons,activeLedgers,positiveEnergyRows,maxSimultaneous};
}

console.log(JSON.stringify(run(),null,2));
