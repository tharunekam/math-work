function replay(){
  const check=(c,m)=>{if(!c)throw Error(m)};
  const M=2**22;
  let r=0;
  for(let m=2;m<M;m*=2){if((r*r-r+2)%(2*m)!==0)r+=m;check((r*r-r+2)%(2*m)===0,"Hensel")}
  const s=1-r;
  const mod=(a,m)=>((a%m)+m)%m;
  const val=x=>{x=mod(x,M);check(x!==0,"insufficient precision");let k=0;while(x%2===0){x/=2;k++}return k};
  let seed=0x7832d190; const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
  const stat={field:"Q(sqrt(-7)), norm a²+ab+2b²",precision:22,root0:r,root1:mod(s,M),configurations:0,pairs:0,normChecks:0,blockChecks:0,unitRealized:0,positiveUnique:0,twoCertified:0,twoByPositiveUnique:0,additionalOverUnitVsDiameter:0,allLevelsUnique:0,ambiguousEveryPositive:0,maxCertifiedLevels:0,failures:0};
  function run(A){
    const n=A.length, E=[], mult=new Map(), total=new Map();let a0=Infinity,b0=Infinity,D=0;
    const R=A.map(([a,b])=>[mod(a+b*r,M),mod(a+b*s,M)]);
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
      const a=A[i][0]-A[j][0],b=A[i][1]-A[j][1],d=a*a+a*b+2*b*b;
      const x=val(R[i][0]-R[j][0]),y=val(R[i][1]-R[j][1]);
      check(x+y===val(d),"norm additivity");
      E.push([i,j,d,x,y]);a0=Math.min(a0,x);b0=Math.min(b0,y);D=Math.max(D,d);mult.set(d,(mult.get(d)||0)+1);stat.normChecks++;
    }
    for(let [i,j,d,x,y] of E){
      x-=a0;y-=b0;const k=x+y;
      if(!total.has(k))total.set(k,{types:new Set(),max:0});
      const t=total.get(k);t.types.add(x+","+y);t.max=Math.max(t.max,d);
    }
    check(total.has(0),"simultaneously minimal pair");stat.unitRealized++;
    const cert=[];let pos=false;
    for(let [k,t] of total){
      if(t.types.size!==1)continue;
      const [u,v]=[...t.types][0].split(",").map(Number);
      const h=u+a0,l=v+b0, m=2**h, q=2**l;
      function tag(i){const [a,b]=R[i];const ba=Math.floor(a/m)%2,bb=Math.floor(b/q)%2;return [a%m,b%q,ba===bb,ba]}
      const tags=R.map((_,i)=>tag(i));
      for(const [i,j,d,x,y] of E){
        const T=tags[i],S=tags[j];
        const block=T[0]===S[0]&&T[1]===S[1]&&T[2]===S[2]&&T[3]!==S[3];
        check(block===(x+y-a0-b0===k),"joint split block");stat.blockChecks++;
      }
      check(mult.get(t.max)<=n,"rare maximum");cert.push(t.max);if(k>0)pos=true;
    }
    const rare=[...mult.values()].filter(c=>c<=n).length;
    check(new Set(cert).size===cert.length&&cert.length<=rare,"distinct rare certificates");
    check(mult.get(D)<=n,"diameter");
    const ud=total.get(0).max!==D;
    if(pos)stat.positiveUnique++;
    if(pos||ud){stat.twoCertified++;check(rare>=2,"two rare")}
    if(pos){stat.twoByPositiveUnique++;if(!ud)stat.additionalOverUnitVsDiameter++;}
    if(cert.length===total.size){stat.allLevelsUnique++;check(n<=2**rare,"binary code bound")}
    if(!pos)stat.ambiguousEveryPositive++;
    stat.maxCertifiedLevels=Math.max(stat.maxCertifiedLevels,cert.length);stat.configurations++;stat.pairs+=E.length;
  }
  const grid=Array.from({length:12},(_,i)=>[i%4,Math.floor(i/4)]);
  for(let mask=0;mask<(1<<grid.length);mask++){
    const A=grid.filter((_,i)=>mask>>i&1);if(A.length>=5&&A.length<=10)run(A);
  }
  for(let t=0;t<16000;t++){
    const n=5+rand(19), A=[],seen=new Set();
    const mode=t%4;
    while(A.length<n){
      let a=rand(29)-14,b=rand(29)-14;
      if(mode===1){a*=2;b*=2}
      if(mode===2){a*=4;b*=2}
      if(mode===3){a=2*a+(A.length%2);b=2*b+(A.length%2)}
      const k=a+","+b;if(!seen.has(k)){seen.add(k);A.push([a,b])}
    }
    run(A)
  }
  return stat;
}
console.log(JSON.stringify(replay(),null,2));
