function arithmeticRows(entry,r) {
  const k=entry.k, rows=entry.prime_rows.map(BigInt), D=BigInt(entry.small_dilation), J=BigInt(entry.interval_site_count);
  const old=entry.marked_sites.map(BigInt), residues=rows.map((p,i)=>old[entry.tags.findIndex(tags=>tags.includes(i+'x'))]%p);
  const sites=[],tags=[];
  for(let i=0;i<k;i++)for(let j=i+1;j<k;j++){
    sites.push(old[entry.tags.findIndex(t=>t.includes(i+'x')&&t.includes(j+'x'))]);tags.push([i,j]);
  }
  function safe(n,T){
    if(n<0n||n>=J||sites.includes(n))return false;
    for(let j=0;j<k;j++){
      const a=n%rows[j],intended=T.includes(j);
      if((a===residues[j])!==intended)return false;
      for(let t=0;t<sites.length;t++)if((sites[t]%rows[j]===a)!==(intended&&tags[t].includes(j)))return false;
    }
    return true;
  }
  for(let i=0;i<k;i++){
    const step=D*rows[i],example=old[entry.tags.findIndex(t=>t.includes(i+'x'))];let n=example%step;
    while(n<J&&!safe(n,[i]))n+=step;
    if(n>=J)throw Error('no private site '+[k,i]);sites.push(n);tags.push([i]);
  }
  for(let h=0;h<r;h++){let n=0n;while(n<J&&!safe(n,[]))n+=D;if(n>=J)throw Error('no isolate');sites.push(n);tags.push([])}
  for(let i=0;i<k;i++){
    for(let a=2n;a*a<=rows[i];a++)if(rows[i]%a===0n)throw Error('composite label');
    for(let j=0;j<i;j++)if(rows[i]*rows[j]<J)throw Error('insufficient pair product');
  }
  return{k,r,rows:rows.map(String),sites:sites.map(String),tags,span:String(J),residues:residues.map(String)};
}
function directSingle(row,edgeMask,r) {
  const k=row.k,primes=row.rows.map(BigInt), sites=row.sites.map(BigInt), edges=[];
  for(let i=0;i<k;i++)for(let j=i+1;j<k;j++)edges.push([i,j]);
  const removed=new Set(edges.filter((_,index)=>edgeMask&(1<<index)).map(t=>t.join(',')));
  let isolates=0;
  const marks=sites.filter((_,i)=>{const tags=row.tags[i];if(!tags.length)return ++isolates<=r;return !removed.has(tags.join(','))});
  const pop=x=>{let n=0;while(x){x&=x-1;n++}return n};
  const n=marks.length,cap=k*(k+1)/2-removed.size;
  if(n>30||n!==cap+r)throw Error('interval cardinality');
  const opts=primes.map(p=>{const m=new Map();for(let i=0;i<n;i++){const a=marks[i]%p;m.set(a,(m.get(a)||0)|(1<<i))}return [0,...m.values()]});
  const suffix=[0];for(let i=k-1;i>=0;i--)suffix.unshift(suffix[0]+Math.max(...opts[i].map(pop)));
  let count=0;
  function visit(i,union){if(pop(union)+suffix[i]<cap)return;if(i===k){if(pop(union)!==cap)throw Error('upper bound');count++;return}for(const c of opts[i])visit(i+1,union|c)}
  visit(0,0);
  const fall=(a,b)=>{let z=1;for(let i=0;i<b;i++)z*=a-i;return z};
  const D=h=>{let a=0;for(let M=0;M<2**h;M++){let z=pop(M);a+=(z%2?-1:1)*fall(r+h-z,h-z)}return a};
  let expected=0;
  for(let H=0;H<(1<<k);H++){
    if(edges.some(([i,j],t)=>(H&(1<<i))&&(H&(1<<j))&&!(edgeMask&(1<<t))))continue;
    expected+=D(pop(H));
  }
  if(count!==expected)throw Error('clique formula '+[k,r,edgeMask,count,expected]);
  return {k,r,edgeMask,s:removed.size,assignments:opts.reduce((a,b)=>a*b.length,1),maximum:cap,minimizing_count:count};
}
const entries=require('./prime-row-examples.json').examples;let cases=0,assignments=0;const base_coordinates=entries.map(e=>arithmeticRows(e,3));for(const e of base_coordinates){for(const r of [1,2,3]){const n=e.k*(e.k-1)/2,masks=e.k<=5?Array.from({length:2**n},(_,i)=>i):[0,1,3,15,31,305,258,1111,1023,12365,19892,2**n-1];for(const m of masks){const z=directSingle(e,m,r);cases++;assignments+=z.assignments}}}if(cases!==3324||assignments!==1269185118)throw Error('case count');console.log(JSON.stringify({cases,represented_assignments:assignments,base_coordinates}));
