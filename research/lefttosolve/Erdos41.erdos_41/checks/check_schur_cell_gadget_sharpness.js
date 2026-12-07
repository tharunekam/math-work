function run(){
  const receipts=[];
  for(let T=1;T<=16;++T){
    const cells=[],sites=[],owner=new Map(),labels=new Set(),sums=new Set();
    for(let t=1-T;t<=2*T-2;++t){
      const j=t+T-1;
      const a=Math.min(Math.max(t,0),T-1),b=Math.max(t-a,0),c=Math.max(-t,0);
      if(a+b-c!==t||Math.max(a,b,c)>=T)throw Error("residue");
      const u=8n**BigInt(2*j+1),v=8n**BigInt(2*j+2);
      for(const [cell,res] of [[u,a],[v,b],[u+v,c]]){
        if(owner.has(cell))throw Error("reused cell");
        const x=BigInt(T)*cell+BigInt(res);cells.push(cell);sites.push(x);owner.set(cell,{site:x,gadget:j});
      }
    }
    for(let i=0;i<sites.length;++i)for(let j=i;j<sites.length;++j)for(let k=j;k<sites.length;++k){
      const z=sites[i]+sites[j]+sites[k];if(sums.has(z))throw Error("B3 collision");sums.add(z);
    }
    let distinctRoles=0,ordered=0,cellTriples=0;
    for(let i=0;i<sites.length;++i)for(let j=i;j<sites.length;++j){
      const neg=owner.get(cells[i]+cells[j]);if(!neg)continue;
      ++cellTriples;
      if(i===j||neg.site===sites[i]||neg.site===sites[j]||neg.gadget!==owner.get(cells[i]).gadget||neg.gadget!==owner.get(cells[j]).gadget)throw Error("unplanted cell record");
      const val=Number(sites[i]+sites[j]-neg.site);if(labels.has(val))throw Error("signed coincidence");
      labels.add(val);ordered+=2;distinctRoles+=3;
    }
    for(let t=1-T;t<=2*T-2;++t)if(!labels.has(t))throw Error("unfilled signed position");
    if(labels.size!==3*T-2||ordered!==2*(3*T-2)||distinctRoles!==sites.length||sites.some(x=>x<=BigInt(2*T-2)))throw Error("capacity");
    receipts.push({width:T,sites:sites.length,signedLabels:labels.size,orderedRecords:ordered,cellTriples,
      disjointTripleRoles:distinctRoles,distinctOrdinaryTripleSums:sums.size,largestSiteBits:sites.at(-1).toString(2).length});
  }
  return receipts;
}

console.log(JSON.stringify(run(),null,2));
