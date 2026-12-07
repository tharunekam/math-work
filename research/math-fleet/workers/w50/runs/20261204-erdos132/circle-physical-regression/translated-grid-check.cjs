function exactTranslatedGrids() {
  let state=142109, pairs=0,chains=0,edges=0,maxFibre=0,exercisedTwice=0,largestJump=0,maxChain=0;
  const choose=(n)=>{state=(Math.imul(1664525,state)+1013904223)>>>0;return state%n;};
  for(let trial=0;trial<1000;trial++) {
    const g=2+choose(23), X=[0],Y=[0], diffs=new Map(), versions=[];
    for(let i=0;i<g;i++) {
      let v;
      if(i%2===1&&choose(4)!==0)v=versions[i-1];
      else {
        do {v=[1+choose(55),1+choose(59)];} while(diffs.has(v.join(",")));
      }
      const k=v.join(",");
      diffs.set(k,(diffs.get(k)||0)+1);
      if(diffs.get(k)>2)throw Error("index generation");
      versions.push(v);X.push(X[i]+v[0]);Y.push(Y[i]+v[1]);
    }
    const U=new Set([0]),V=new Set([0]);
    for(let i=1;i<g;i++)if(versions[i].join(",")===versions[i-1].join(",")) {
      U.add(X[i]-X[i-1]);V.add(Y[i]-Y[i-1]);
    }
    for(let t=0;t<5;t++){U.add(choose(43)-21);V.add(choose(67)-33);}
    function ranks(seq,shifts) {
      const values=new Set();for(const a of seq)for(const t of shifts)values.add(a+t);
      const list=[...values].sort((a,b)=>a-b);return new Map(list.map((a,i)=>[a,i]));
    }
    const xRank=ranks(X,U),yRank=ranks(Y,V), M=Math.max(xRank.size,yRank.size);
    const H=Math.floor(4*M/g)+1, mult=new Map();let light=0;
    for(const u of U)for(const v of V){
      chains++;let sum=0;
      for(let i=0;i<g;i++){
        const a=xRank.get(X[i]+u),b=yRank.get(Y[i]+v),h=xRank.get(X[i+1]+u)-a,k=yRank.get(Y[i+1]+v)-b;
        if(h<=0||k<=0)throw Error("rank monotonicity");
        const code=[a,b,h,k].join(","), number=1+(mult.get(code)||0);
        mult.set(code,number);if(number>2)throw Error("too many translated preimages");
        if(number===2)exercisedTwice++;
        maxFibre=Math.max(maxFibre,number);largestJump=Math.max(largestJump,h,k);
        if(h<=H&&k<=H)light++;
        sum+=h+k;edges++;
      }
      if(sum>2*(M-1))throw Error("telescope");
    }
    if(2*light<g*U.size*V.size||light>2*M**2*H**2)throw Error("short edge capacity");
    if(BigInt(g)**3n*BigInt(U.size*V.size)>100n*BigInt(M)**4n)throw Error("census");
    maxChain=Math.max(maxChain,g);pairs++;
  }
  return {integerGrids:pairs,translatedChains:chains,directedEdges:edges,maxEdgePreimages:maxFibre,edgesReceivingSecondPreimage:exercisedTwice,maximumObservedRankJump:largestJump,longestIndexedGapSequence:maxChain};
}

console.log(JSON.stringify(exactTranslatedGrids(),null,2));
