function verifyDenseExtensions() {
  const prime=n=>{if(n<2)return false;for(let k=2;k*k<=n;++k)if(n%k===0)return false;return true;};
  function fullBlock(p) {
    let generator=2;
    for(;;++generator) {
      const residues=new Set();
      let r=1;
      do {residues.add(r);r=r*generator%p;} while(r!==1);
      if(residues.size===p-1)break;
    }
    const raw=[];
    let r=1;
    for(let i=0;i<p-1;++i) {
      const x=i+(p-1)*(((i-r)%p+p)%p);
      if(x%(p-1)!==i||x%p!==r||x>=p*(p-1))throw Error('invalid CRT point');
      raw.push(x);
      r=r*generator%p;
    }
    return raw.sort((a,b)=>a-b);
  }
  const sidon=points=>{
    const sums=new Set();
    for(let i=0;i<points.length;++i)for(let j=0;j<=i;++j) {
      const s=points[i]+points[j];if(sums.has(s))return false;sums.add(s);
    }
    return true;
  };
  const D=6,seeds=[];
  for(let mask=0;mask<64;++mask) {
    const pts=Array.from({length:D},(_,i)=>i+1).filter(x=>(mask>>(x-1))&1);
    if(sidon(pts))seeds.push(pts);
  }
  let cases=0,checkedPairs=0,totalLoss=0;
  const summaries=[];
  for(const K of [2,4,8,16,32,64]) {
    let p=K*(D+1)+1;while(!prime(p))++p;
    if(p>2*K*(D+1))throw Error('Bertrand');
    const Q=fullBlock(p),M=p*(p-1),shift=M+D+1,T=Q.map(x=>x+shift);
    if(!sidon(Q))throw Error('raw block');
    const bad=new Set(),seen=new Set();
    for(let j=0;j<T.length;++j)for(let i=j-1;i>=0&&T[j]-T[i]<=D;--i) {
      const diff=T[j]-T[i];
      if(seen.has(diff))throw Error('unqualified difference');seen.add(diff);bad.add(T[j]);
    }
    const keep=T.filter(x=>!bad.has(x));
    for(const P of seeds) {
      const S=P.concat(keep);
      if(!sidon(S)||bad.size>D||K*S.length<(K-1)*p||S.at(-1)>2*p*p)throw Error('extension');
      if(S.filter(x=>x<=D).join()!==P.join())throw Error('seed');
      ++cases;totalLoss+=bad.size;checkedPairs+=S.length*(S.length+1)/2;
    }
    summaries.push({K,p,available:p-1,removed:bad.size,retained:keep.length,cutoff:2*p*p});
  }
  return {cap:D,positive_sidon_seeds:seeds.length,extensions:cases,unordered_sums_including_diagonals:checkedPairs,total_points_removed:totalLoss,rows:summaries,result:'pass'};
}
console.log(JSON.stringify(verifyDenseExtensions(),null,2));
