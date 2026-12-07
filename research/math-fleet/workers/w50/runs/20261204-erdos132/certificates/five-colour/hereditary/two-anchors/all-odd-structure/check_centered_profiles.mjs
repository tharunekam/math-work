// Exhaustively test anchored subsets of the N-th roots; any nonempty subset
// can be rotated to put an occupied site at residue 0. Equal Euclidean chord
// lengths on these roots correspond exactly to equal min(delta,N-delta).
export function audit(limit=23) {
  const byOrder=[];
  let total=0,accepted=0;
  for(let n=3;n<=limit;n++){
    const bound=2**n;
    let scanned=0,good=0,defaults=[];
    const chord=(i,j)=>{const t=Math.abs(i-j);return Math.min(t,n-t)};
    for(let S=1;S<bound;S+=2){
      let k=0,bits=S;
      while(bits){bits&=bits-1;k++}
      if(k<3||(k&1)===0)continue;
      scanned++;
      const row=new Uint8Array(1+(n>>1));
      for(let j=1;j<n;j++)if(S&(1<<j))row[chord(0,j)]++;
      if(row.some(a=>a!==0&&a!==2))continue;
      let valid=true;
      const all=new Uint16Array(row.length);
      for(let x=0;x<n&&valid;x++)if(S&(1<<x)){
        const cx=new Uint8Array(row.length);
        for(let y=0;y<n;y++)if(y!==x&&(S&(1<<y))){
          const h=chord(x,y);
          cx[h]++;
          if(x<y)all[h]++;
        }
        for(let h=1;h<row.length;h++)if(cx[h]!==row[h]){valid=false;break}
      }
      if(!valid)continue;
      if(n%6===0 && all[n/6]!==0)throw Error('circumradius already present');
      if(all.some(a=>a!==0&&a!==k))throw Error('old pair multiplicity');
      if(all.filter(x=>x).length!==(k-1)/2)throw Error('count of nonzero distances');
      if(n%k!==0)throw Error('nondivisor subgroup size');
      let regular=0;
      for(let i=0;i<k;i++)regular+=2**(i*(n/k));
      if(S!==regular)throw Error('found nonregular subset');
      defaults.push(k);good++;
    }
    const expected=[];
    for(let k=3;k<=n;k+=2)if(n%k===0)expected.push(k);
    const sizes=defaults.sort((a,b)=>a-b);
    if(JSON.stringify(sizes)!==JSON.stringify(expected))throw Error('missing regular subset');
    byOrder.push({order:n,anchored_odd_subsets:scanned,accepted:good,accepted_sizes:sizes});
    total+=scanned;accepted+=good;
  }
  return {method:'Direct equal-chord row enumeration on anchored cyclic subsets; center distance is the chord at central angle pi/3',min_cardinality:3,largest_ambient_polygon:limit,anchored_subsets_checked:total,accepted_regular_subsets:accepted,by_order:byOrder};
}

if (typeof process!=='undefined' && process.argv[1]?.endsWith('check_centered_profiles.mjs')) {
  console.log(JSON.stringify(audit(),null,2));
}
