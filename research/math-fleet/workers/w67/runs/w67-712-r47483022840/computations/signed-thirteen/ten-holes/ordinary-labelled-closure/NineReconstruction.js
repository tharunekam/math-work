function markedNineReconstruction(coreSource, relabelSource) {
  const witnessBlock=coreSource.split("def sixWitnesses : List Witness := [")[1].split("\n]")[0];
  const witnesses=Array.from(witnessBlock.matchAll(/⟨([0-9]+), ([0-9]+), ([0-9]+), ([0-9]+)⟩/g),m=>m.slice(1).map(Number));
  function table(name){
    const part=relabelSource.split("def "+name+" : ")[1].split(":= [")[1].split("\n]")[0];
    return JSON.parse(("["+part+"]").replaceAll("(","[").replaceAll(")","]"));
  }
  const oldTable=table("eightParents"),nextTable=table("nineParents"),sixes=table("sixToEight"),records=table("eightToNine");
  const range=n=>Array.from({length:n},(_,i)=>i);
  const pop=n=>n===0?0:1+pop(n&(n-1));
  const masks=(n,k)=>range(1<<n).filter(m=>pop(m)===k);
  const act=(r,m)=>r.reduce((out,j,i)=>out|((m>>i&1)<<j),0);
  const insert=(v,m)=>(m&((1<<v)-1))|((m>>v)<<(v+1));
  const sorted=x=>[...x].sort((a,b)=>a-b).join(",");
  const inv=r=>range(r.length).map(v=>r.indexOf(v));
  function checkMap(n,r) {
    if(sorted(r)!==sorted(range(n))||r[0]!==0||r[1]!==1)throw Error("permutation");
    const s=inv(r),ps=masks(n,2),ts=masks(n,3),images=ps.map(x=>act(r,x));
    if(sorted(images)!==sorted(ps)||ps.some(p=>act(s,act(r,p))!==p))throw Error("pair image");
    let incidences=0;
    for(const t of ts) for(const p of ps)if((t&p)===p) {
      ++incidences; if((act(r,t)&act(r,p))!==act(r,p))throw Error("triangle image");
    }
    return incidences;
  }
  const unique=new Set(),assembled=new Set(),counts=[0,0,0],mapCounts=[0,0,0];let flags=0,sourceSteps=0,movedEdges=0,newIncidences=0;
  for(const [k,g,kind,code] of witnesses){
    const base=sixes[kind],coreMap=range(6).map(j=>(code>>(3*j))&7),rho=[0,1,...inv(coreMap).map(j=>base[2][2+j])];
    if(rho.some(x=>x<0))throw Error("bad eight permutation");
    const old=oldTable[base[1]],oldInv=inv(rho);
    const markedCore=masks(6,3).filter((_,i)=>(k>>i)&1).map(t=>t<<2);
    const oldLink=masks(6,2).filter((_,i)=>!((g>>i)&1));
    const physical=[...markedCore,...oldLink.map(p=>(p<<2)|1),...oldLink.map(p=>(p<<2)|2)];
    if(sorted(old.map(t=>act(oldInv,t)))!==sorted(physical))throw Error("old graph");
    for(const p of [...masks(8,2),...masks(8,3)]) {
      ++sourceSteps;
      if(act(oldInv,act(rho,p))!==p)throw Error("inverse");
    }
    for(const [ix,link,target,sigma] of records)if(ix===base[1]){
      for(let v=2;v<=8;v++){
        const combined=range(9).map(j=>sigma[j===v?8:rho[j-(j>v?1:0)]]);
        const rebuilt=[...old.map(t=>insert(v,act(oldInv,t))),...link.map(p=>insert(v,act(oldInv,p))|(1<<v))];
        if(sorted(rebuilt.map(x=>act(combined,x)))!==sorted(nextTable[target]))throw Error("assembled family");
        flags++;counts[target]++;movedEdges+=rebuilt.length;assembled.add(sorted(rebuilt));
        const key=combined.join(",");if(!unique.has(key)){unique.add(key);mapCounts[target]++;newIncidences+=checkMap(9,combined);}
      }
    }
  }
  if(witnesses.length!==420||records.length!==7||counts.includes(0))throw Error("table sizes");
  return {witnesses:witnesses.length,records:records.length,flags,flagsByNineTarget:counts,physicalNineEdgeFamilies:assembled.size,distinctNinePermutations:unique.size,distinctMapFirstTarget:mapCounts,sourceRoundTrips:sourceSteps,matchedNineEdges:movedEdges,validatedPairTriangleIncidences:newIncidences};
}
