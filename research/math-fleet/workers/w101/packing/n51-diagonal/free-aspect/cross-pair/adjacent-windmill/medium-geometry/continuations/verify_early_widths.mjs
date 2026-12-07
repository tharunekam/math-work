export function verifyWidths(earlyWidths,physical,seed=197381,tests=3500) {
  const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/2**32*n);};
  function reachable(ks,mask,g) {
    let x=1n;for(let i=0;i<ks.length;i++)if(mask&(1<<i)){
      const k=BigInt(ks[i]);x|=x<<k|x<<(k+1n);
    }return Boolean((x>>BigInt(g))&1n);
  }
  let positive=0,negative=0,physicalEvents=0;
  for(let i=0;i<tests;i++) {
    const n=4+rand(5),labels=Array.from({length:n},(_,j)=>n+5-j);
    const q=2+rand(3),gaps=Array.from({length:q},()=>1+rand(26));
    const end=new Int16Array(38);for(let j=0;j<q;j++)end[2+j]=gaps[j];
    function visit(j,req){
      if(req.every(x=>!x))return true;
      if(j===n)return false;
      if(visit(j+1,req))return true;
      for(let g=0;g<q;g++)for(const width of [labels[j],labels[j]+1])if(width<=req[g]){
        req[g]-=width;const ok=visit(j+1,req);req[g]+=width;if(ok)return true;
      }return false;
    }
    const expect=visit(0,gaps.slice()),gate=earlyWidths(labels,Infinity);
    const got=gate.apply(2,(1<<n)-1,end,(m,w)=>reachable(labels,m,w));
    if(got!==expect)throw Error('independent assignment mismatch');
    if(got)positive++;else negative++;
  }
  for(const b of physical)for(const flip of [false,true]){
    if(b.labels.length>30)continue;
    const ps=b.tiles.map(([k,x,y,w,h])=>flip?[k,x,h,w]:[k,y,w,h]);
    const labels=[...b.labels].sort((a,b)=>b-a),gate=earlyWidths(labels,Infinity);
    for(const y of [...new Set(ps.map(p=>p[1]))].filter(y=>y>0)){
      const end=new Int16Array(b.side+1);let m=0;
      for(const [k,s,w,h]of ps){if(s<y)end[s+h]+=w;else m|=1<<labels.indexOf(k);}
      if(!gate.apply(y,m,end,(a,w)=>reachable(labels,a,w)))throw Error('rejected physical layout '+b.mask);
      physicalEvents++;
    }
  }
  return {tests,positive,negative,physicalEvents};
}