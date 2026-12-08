function audit(){
  function choose(n,k){if(k<0||k>n)return 0;let a=1;for(let j=1;j<=k;j++)a=a*(n-j+1)/j;return a;}
  function pop(n){let count=0;while(n){n&=n-1;count++;}return count;}
  function pairs(n){const e=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)e.push([i,j]);return e;}
  function sites(n,m){return Array.from({length:1<<n},(_,i)=>i).filter(x=>pop(x)===m);}
  function positions(edges,site){return edges.flatMap(([i,j],p)=>(site>>i&site>>j&1)?[p]:[]);}
  function restrict(g,subset){return subset.reduce((v,p,i)=>v|((g>>p&1)<<i),0);}
  function projectionTest(n,m,family){
    const edges=pairs(n);let product=1n;
    for(const mask of sites(n,m)){const sub=positions(edges,mask),values=new Set(family.map(g=>restrict(g,sub)));product*=BigInt(values.size);}
    const left=BigInt(family.length)**BigInt(choose(n-2,m-2));
    if(product<left)throw Error("projection inequality");
    return Number(product===left);
  }
  let arbitraryFamilies=0,sharpProjections=0;
  for(let mask=0;mask<256;mask++){const family=Array.from({length:8},(_,i)=>i).filter(i=>mask>>i&1);
    for(const m of [2,3]){sharpProjections+=projectionTest(3,m,family);arbitraryFamilies++;}}
  let state=82762139;
  function random(){state=(Math.imul(1664525,state)+1013904223)>>>0;return state;}
  let sampledFamilies=0;
  for(let n=4;n<=8;n++){const limit=2**choose(n,2);
    for(let sample=0;sample<24;sample++){
      const family=[...new Set(Array.from({length:1+sample*7},()=>random()%limit))];
      for(let m=2;m<=n;m++){sharpProjections+=projectionTest(n,m,family);sampledFamilies++;}
    }
  }
  const sparseCounts=[];let graphTests=0;
  for(let n=0;n<=7;n++){const edges=pairs(n),masks=[];
    for(let m=6;m<=n;m++)for(const S of sites(n,m)){const p=positions(edges,S);masks.push([m,p.reduce((v,i)=>v|(1<<i),0)]);}
    const counts=Array(n+1).fill(0);
    for(let g=0;g<2**edges.length;g++){
      let first=n+1;for(const [m,mask]of masks)if(pop(g&mask)>2*m){first=m;break;}
      counts[first-1]++;graphTests++;
    }
    for(let m=n-1;m>=0;m--)counts[m]+=counts[m+1];
    for(let m=0;m<=Math.min(n,5);m++)if(counts[m]!==2**edges.length)throw Error("order-five threshold");
    if(n===6&&counts[6]!==2**15-choose(15,2)-15-1)throw Error("first dense configurations");
    sparseCounts.push({n,counts});
  }
  let reconstructed=0,chartsChecked=0;
  for(let n=1;n<=6;n++){const edges=pairs(n);
    for(let h=1;h<=n;h++){const q=Math.ceil(n/h);
      const charts=[];for(let a=0;a<q;a++)for(let b=0;b<q;b++){let site=0;for(let x=0;x<n;x++)if(Math.floor(x/h)===a||Math.floor(x/h)===b)site|=1<<x;
        if(pop(site)>2*h)throw Error("oversize chart");charts.push(positions(edges,site));chartsChecked++;}
      for(let g=0;g<2**edges.length;g++){let restored=0;for(const p of charts){const value=restrict(g,p);for(let j=0;j<p.length;j++)restored|=((value>>j)&1)<<p[j];}
        if(g!==restored)throw Error("reconstruction");reconstructed++;}
    }
  }
  return {arbitraryFamilies,sampledFamilies,sharpProjections,graphTests,sparseCounts,reconstructed,chartsChecked};
}

console.log(JSON.stringify(audit(), null, 2));
