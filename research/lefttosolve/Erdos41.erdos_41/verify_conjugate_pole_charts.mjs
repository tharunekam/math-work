// Verify conjugate-pole B_h charts inside actual quadratic fields F_p[i].
function audit(p) {
  const m=x=>(x%p+p)%p, squares=new Set(Array.from({length:p},(_,x)=>m(x*x)));
  const n=Array.from({length:p-2},(_,i)=>i+2).find(x=>!squares.has(x));
  const enc=(a,b)=>m(a)+p*m(b), ab=x=>[x%p,Math.floor(x/p)];
  const bar=x=>{const [a,b]=ab(x);return enc(a,-b);};
  const sub=(x,y)=>{const [a,b]=ab(x),[c,d]=ab(y);return enc(a-c,b-d);};
  const mul=(x,y)=>{const [a,b]=ab(x),[c,d]=ab(y);return enc(a*c+n*b*d,a*d+b*c);};
  const inv=x=>{const norm=mul(x,bar(x));let k=1;while(m(k*norm)!==1)k++;return mul(k,bar(x));};
  const all=Array.from({length:p*p},(_,i)=>i), cases=[];
  for (const kind of ['split','fixedPointFree']) {
    const pool=all.filter(z=>z<bar(z)&&(kind==='split'?z%p===0:mul(z,bar(z))===n));
    const sites=Array.from({length:p+(kind==='fixedPointFree'?1:0)},(_,i)=>i);
    const h=Math.min(3,pool.length), poles=pool.slice(0,h);
    const vectors=sites.map(t=>poles.map(z=>t===p?1:mul(sub(t,z),inv(sub(t,bar(z))))));
    const tau=t=>kind==='split'?m(-t):(t===0?p:t===p?0:mul(n,inv(t)));
    for (const v of vectors) for (const c of v) if (mul(c,bar(c))!==1) throw Error('not norm one');
    const badMasks=new Set(), seen=new Map(); let triples=0;
    function rows(start,left,acc,mask) {
      if (!left) {
        const key=acc.join(',');for(const other of (seen.get(key)||[])) badMasks.add(mask|other);
        if(!seen.has(key))seen.set(key,[]);seen.get(key).push(mask); triples++;return;
      }
      for(let i=start;i<sites.length;i++) rows(i,left-1,acc.map((a,j)=>mul(a,vectors[i][j])),mask|1<<i);
    }
    rows(0,h,poles.map(()=>1),0);
    const nMasks=1<<sites.length,closure=new Uint8Array(nMasks); for(const mask of badMasks) closure[mask]=1;
    for(let bit=1;bit<nMasks;bit*=2) for(let mask=0;mask<nMasks;mask++) if(mask&bit) closure[mask]|=closure[mask^bit];
    let accepted=0,maximum=0;
    for(let mask=0;mask<nMasks;mask++) {
      let pairs=0,size=0;
      for (const t of sites) if(mask&(1<<t)) {size++;if(t<=tau(t)&&(mask&(1<<tau(t))))pairs++;}
      if (Boolean(closure[mask])!==(pairs>1)) throw Error(kind+' at '+mask);
      if(pairs<=1){accepted++;maximum=Math.max(maximum,size);}
    }
    if(maximum!==(p+(kind==='split'?1:3))/2)throw Error('maximum');
    cases.push({p,kind,h,parameterSets:nMasks,products:triples,accepted,maximum});
  }
  return cases;
}
const results=[5,7,11,13].flatMap(audit);
console.log(JSON.stringify(results));
