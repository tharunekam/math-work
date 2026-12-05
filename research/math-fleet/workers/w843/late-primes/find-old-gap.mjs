function oldGap(primes,d) {
  const all=Array.from({length:d-1},(_,i)=>i+1);
  const a=Array(primes.length).fill(-1);
  let nodes=0;
  function solve(S,F) {
    nodes++;
    if(!S.length) {for(const i of F){const p=primes[i];a[i]=Array.from({length:p},(_,r)=>r).find(r=>r!==0&&r!==d%p);}return true;}
    const allrows=F.map(i=>{
      const p=primes[i],m=new Map();
      for(const n of S){const r=n%p;if(r===0||r===d%p)continue;if(!m.has(r))m.set(r,[]);m.get(r).push(n);}
      return m;
    });
    const capacity=allrows.reduce((s,m)=>s+Math.max(0,...[...m.values()].map(s=>s.length)),0);
    if(capacity<S.length)return false;
    let opts=null;
    for(const n of S) {
      const choices=[];
      for(let j=0;j<F.length;j++) {
        const r=n%primes[F[j]],row=allrows[j].get(r);
        if(row)choices.push({i:F[j],r,row});
      }
      if(!choices.length)return false;
      if(opts===null||choices.length<opts.length)opts=choices;
    }
    opts.sort((x,y)=>y.row.length-x.row.length||x.i-y.i);
    for(const {i,r,row} of opts) {
      a[i]=r;const covered=new Set(row);
      if(solve(S.filter(n=>!covered.has(n)),F.filter(k=>k!==i)))return true;
      a[i]=-1;
    }
    return false;
  }
  let ok=false;
  for(let b=0;b<3&&!ok;b++)for(let c=0;c<5&&!ok;c++){
    if(b===0||b===d%3||c===0||c===d%5)continue;
    a[0]=1;a[1]=b;a[2]=c;
    ok=solve(all.filter(n=>n%2!==1&&n%3!==b&&n%5!==c),primes.map((_,i)=>i).slice(3));
  }
  if(ok) {
    if(a.some((r,i)=>r<0||r===0||r===d%primes[i]))throw Error('endpoint removed');
    if(!all.every(n=>primes.some((p,i)=>n%p===a[i])))throw Error('interior hole');
  }
  return {old_primes:primes,distance:d,old_assignment:ok?a:null,nodes};
}

const primes=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67];
console.log(JSON.stringify(oldGap(primes,142),null,2));
