function verifyWeightedSpectralCompression(){
  let state=0x935ab321;
  function rand(n){state=(Math.imul(state,1664525)+1013904223)>>>0;return state%n;}
  function b3(a){const s=new Set();for(let i=0;i<a.length;i++)for(let j=i;j<a.length;j++)for(let k=j;k<a.length;k++){let z=a[i]+a[j]+a[k];if(s.has(z))return false;s.add(z);}return true;}
  function shuffle(a){a=[...a];for(let i=a.length-1;i>0;i--){const j=rand(i+1);[a[i],a[j]]=[a[j],a[i]];}return a;}
  const rows=[[0,4,5,23,44,55,169,267,462,614,824,1056,1347,1719,2074]];
  for(let k=0;k<35;k++){let a=[rand(6)];while(a.length<5+rand(6)){let x=a[a.length-1]+1+rand(17);while(!b3([...a,x]))x++;a.push(x);}rows.push(a);}
  let configurations=0,labels=0,scalarChecks=0,blockChecks=0,sharpCases=0;
  const sq=x=>x*x;
  for(const a of rows){if(!b3(a))throw Error("bad row");for(let rep=0;rep<30;rep++){
    const sh=shuffle(a),p=1+rand(a.length-2),P=sh.slice(0,p),F=sh.slice(p);
    const ds=[0];for(const x of F)for(const y of F)if(x!==y)ds.push(x-y);
    const lab=new Set();for(const d of ds)for(const z of P){if(lab.has(z+d))throw Error("signed labels");lab.add(z+d);labels++;}
    const gs=[new Map([[0,1]]),new Map([[F[0]-F[1],1]])];
    for(let j=0;j<4;j++){let g=new Map();for(let l=0;l<12;l++){let d=rand(2*a[a.length-1]+21)-a[a.length-1]-10;g.set(d,(g.get(d)||0)+rand(9)-4);}gs.push(g);}
    for(let gi=0;gi<gs.length;gi++){const g=gs[gi],get=x=>g.get(x)||0,gn=[...g.values()].reduce((a,b)=>a+b*b,0);
      let hs=0,g0hs=0;for(const d of ds)for(const x of P)for(const y of P){const z=sq(get(x-y+d));hs+=z;if(d===0)g0hs+=z;}
      if(hs>p*gn)throw Error("HS bound");blockChecks++;
      if(gi<2){if(hs!==p*gn)throw Error("sharp case");sharpCases++;}
      for(let j=0;j<5;j++){const u=P.map(()=>rand(9)-4),gu=new Map();for(const [k,v] of g)for(let i=0;i<p;i++){const z=k+P[i];gu.set(z,(gu.get(z)||0)+v*u[i]);}
        const norm=[...gu.values()].reduce((a,b)=>a+b*b,0);
        let all=0,scalar=0,zero=0,scalar0=0;
        for(const d of ds){let dot=0;for(let i=0;i<p;i++){const v=gu.get(P[i]+d)||0;all+=v*v;dot+=u[i]*v;if(d===0)zero+=v*v;}scalar+=dot*dot;if(d===0)scalar0=dot*dot;}
        if(all>norm)throw Error("operator Bessel");
        const un=u.reduce((a,b)=>a+b*b,0);
        if(scalar-scalar0>un*(norm-zero))throw Error("weighted scalar");
        scalarChecks++;
      }
      configurations++;
    }
  }}
  return {rows:rows.length,configurations,labels,scalarChecks,blockChecks,sharpCases};
}
console.log(JSON.stringify(verifyWeightedSpectralCompression(),null,2));
