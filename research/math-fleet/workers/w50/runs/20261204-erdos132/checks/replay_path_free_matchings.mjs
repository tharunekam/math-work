function seedCensus(n) {
  const edges=[],edgeIndex=new Map();
  for (let j=0;j<n;j++) for (let i=0;i<j;i++) {
    edgeIndex.set(i*n+j,edges.length); edges.push([i,j]);
  }
  const N=2**edges.length, contains=new Uint8Array(N), support=new Uint8Array(N);
  const vertexMask=edges.map(([a,b])=>(1<<a)|(1<<b));
  let rawPath=0,rawMatching=0;
  for (let i=0;i<edges.length;i++) for (let j=i+1;j<edges.length;j++)
    for (let k=j+1;k<edges.length;k++) {
      const vi=vertexMask[i],vj=vertexMask[j],vk=vertexMask[k];
      const vertices=popcount(vi|vj|vk);
      const m=(1<<i)|(1<<j)|(1<<k);
      if (vertices===5) { contains[m]=1;rawPath++; }
      if (vertices===6) { contains[m]=2;rawMatching++; }
    }
  for (let bit=1;bit<N;bit*=2) for (let base=0;base<N;base+=2*bit)
    for (let j=0;j<bit;j++) contains[base+bit+j] |= contains[base+j];
  const incident=Array.from({length:n},(_,v)=>edges.reduce((s,[a,b],i)=>s|((a===v||b===v)?1<<i:0),0));
  const types=[0,0,0,0];let small=0,largeStars=0,negativeMinors=0;
  for (let mask=0;mask<N;mask++) {
    if(mask) support[mask]=support[mask&(mask-1)]|vertexMask[31-Math.clz32(mask&-mask)];
    const k=popcount(support[mask]);const low=k<=4;
    const star=low?false:incident.some(ar=>(ar&mask)===mask);
    if ((contains[mask]===0)!==(low||star)) throw Error("Template partition fails for "+n+" / "+mask);
    if(n===7&&contains[mask]===2) {
      const pairs=edges.filter((_,i)=>(mask>>i)&1);
      if(pairs.length!==3)throw Error("unexpected edge in a path-free matching");
      const [a,b,c,d,e,f]=pairs.flat(),o=Array.from({length:7},(_,i)=>i).find(i=>!(support[mask]>>i&1));
      const rows=[a,b,c,d,e],cols=[b,a,d,c,f];
      const E=(i,j)=>i===j?0:(mask>>edgeIndex.get(Math.min(i,j)*n+Math.max(i,j)))&1;
      if(o===undefined||!rows.every((i,r)=>cols.every((j,k)=>
        E(i,o)+E(j,o)-E(i,j)===(r===k?-1:0)))) throw Error("negative identity minor failed");
      negativeMinors++;
    }
    if(low) small++;if(star) largeStars++;types[contains[mask]]++;
  }
  const C=(n,k)=>{let r=1;for(let i=0;i<k;i++) r*= (n-i)/(i+1);return Math.round(r)};
  const smallClosed=1+C(n,2)+4*C(n,3)+41*C(n,4);
  const starClosed=n*(2**(n-1)-1-(n-1)-C(n-1,2)-C(n-1,3));
  if(small!==smallClosed||largeStars!==starClosed) throw Error("Closed count mismatch");
  return {n,total:N,templates:{path:rawPath,matching:rawMatching},neither:types[0],path_only:types[1],matching_only:types[2],both:types[3],support_at_most_four:small,remaining_stars:largeStars,negative_identity_minors:negativeMinors};
}
function popcount(x) {let c=0;while(x){x&=x-1;c++}return c}
console.log(JSON.stringify([4,5,6,7].map(seedCensus),null,2));
