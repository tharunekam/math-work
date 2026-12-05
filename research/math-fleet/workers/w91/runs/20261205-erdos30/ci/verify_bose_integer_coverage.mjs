// Check every cyclic Sidon subset containing zero through order 25.
function replay() {
  let sets=0,starts=0,arcs=0,shortPairs=0,wrapping=0;
  for(let m=2;m<=25;m++) {
    function scan(S,next,diff) {
      if(S.length>=2){
        sets++;
        for(let t=0;t<m;t++){
          starts++;
          const dist=S.map(x=>(m+x-t)%m),maxL=Math.min(...dist);
          // All shorter windows produce translates of the same integer set.
          const a=dist.map(x=>x-maxL+1).sort((x,y)=>x-y);
          if(a[0]<1 || a.at(-1)>m-maxL || new Set(a).size!==S.length)throw Error("wrong crop");
          const pairs=new Map();
          for(let j=0;j<a.length;j++) for(let i=0;i<j;i++){
            const d=a[j]-a[i];
            if(pairs.has(d))throw Error("integer Sidon");
            pairs.set(d,a[i]);
          }
          for(let L=0;L<=maxL;L++){
            arcs++;
            if(t+L>=m)wrapping++;
            for(let d=1;d<=L;d++)if(diff.has(d)){
              const b=pairs.get(d);
              if(b===undefined || !a.includes(b+d) || b+maxL-L<1 || b+d+maxL-L>m-L)
                throw Error("represented distance was lost");
              shortPairs++;
            }
          }
        }
      }
      for(let x=next;x<m;x++){
        const z=new Set(diff);
        for(const y of S) {z.add(x-y);z.add(m-(x-y));}
        if(z.size===diff.size+2*S.length)scan([...S,x],x+1,z);
      }
    }
    scan([0],1,new Set());
  }
  return {moduli:[2,25],sets,starts,emptyArcs:arcs,uniquePositiveDifferences:shortPairs,wrappingArcs:wrapping};
}
console.log(JSON.stringify(replay(),null,2));
