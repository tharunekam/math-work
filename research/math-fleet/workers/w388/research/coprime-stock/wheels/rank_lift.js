function prime(n) {
  if(n<2)return false;
  for(let d=2;d*d<=n;d++)if(n%d===0)return false;
  return true;
}

function primeLift(primes, q, ranks, deletionCap) {
  const Q=primes.reduce((x,p)=>x*p,1);
  const phi=primes.reduce((x,p)=>x*(p-1),1);
  const M=Math.max(...ranks)+deletionCap;
  const history=new Float64Array(M+1), initial=[];
  const answer=ranks.map(r=>({r,span:0,count:0,first:Infinity}));
  const count=new Uint16Array(q),shift=new Int32Array(q);
  for(let t=0;t<q;t++)shift[(q-((t*(Q%q))%q))%q]=t;
  let n=0,spanM=0;
  function append(value) {
    if(n<M)initial.push(value);
    history[n%(M+1)]=value;
    if(n>=M)spanM=Math.max(spanM,value-history[(n-M)%(M+1)]);
    for(const row of answer)for(let loss=0;loss<=deletionCap;loss++) {
      const m=row.r+loss;
      if(n<m)continue;
      const left=history[(n-m)%(M+1)],span=value-left;
      if(left>=Q||span<row.span)continue;
      count.fill(0);
      for(let j=n-m+1;j<n;j++)count[history[j%(M+1)]%q]++;
      const start=left%q,end=value%q;
      for(let c=0;c<q;c++) {
        if(c===start||c===end||count[c]!==loss)continue;
        const phase=left+shift[c]*Q;
        if(span>row.span){row.span=span;row.count=0;row.first=Infinity;}
        row.count++;row.first=Math.min(row.first,phase);
      }
    }
    n++;
  }
  const block=new Uint8Array(65536);
  for(let low=0;low<Q;low+=block.length){
    const len=Math.min(Q-low,block.length);
    block.fill(1,0,len);
    for(const p of primes)for(let j=(p-low%p)%p;j<len;j+=p)block[j]=0;
    for(let j=0;j<len;j++)if(block[j])append(low+j);
  }
  if(n!==phi)throw Error('old unit count');
  for(let i=0;i<M;i++)append(initial[i%phi]+(1+Math.floor(i/phi))*Q);
  if(Math.ceil(spanM/(2*q))>deletionCap)throw Error('insufficient deletion cap');
  return {primes,q,Q,phi,child_modulus:Q*q,child_totient:phi*(q-1),
          maximum_old_rank:M,maximum_old_span:spanM,deletion_cap:deletionCap,answer};
}

function doubleLift(primes, q, p, ranks) {
  const Q=primes.reduce((a,b)=>a*b,1),phi=primes.reduce((a,b)=>a*(b-1),1);
  // Old units are odd and omit zero mod 3. In an old-unit quotient progression,
  // three survivors have index diameter at least six.
  if(!primes.includes(2)||!primes.includes(3))throw Error("need a 6-wheel divisor");
  const M=Math.max(...ranks)+4,history=new Float64Array(M+1),first=[];
  const answers=ranks.map(r=>({r,span:0,count:0,first:Infinity}));
  const phases=new Int32Array(q*p);
  const bits=new Uint8Array(1<<M);
  for(let i=1;i<bits.length;i++)bits[i]=bits[i>>1]+(i&1);
  for(let t=0;t<q*p;t++){
    const c=(q-t*(Q%q)%q)%q,d=(p-t*(Q%p)%p)%p;
    phases[c*p+d]=t;
  }
  const leftMasks=new Uint16Array(q),rightMasks=new Uint16Array(p);
  let n=0,maximumSpan=0;
  function append(v) {
    if(n<M)first.push(v);
    history[n%(M+1)]=v;
    if(n>=M)maximumSpan=Math.max(maximumSpan,v-history[(n-M)%(M+1)]);
    for(const row of answers)for(let loss=0;loss<=4;loss++){
      const m=row.r+loss;
      if(n<m)continue;
      const a=history[(n-m)%(M+1)],span=v-a;
      if(a>=Q||span<row.span)continue;
      if(loss>Math.ceil(span/(2*q))+Math.ceil(span/(2*p)))continue;
      leftMasks.fill(0);rightMasks.fill(0);
      for(let i=1;i<m;i++){
        const u=history[(n-m+i)%(M+1)],bit=1<<(i-1);
        leftMasks[u%q]|=bit;rightMasks[u%p]|=bit;
      }
      // A congruence class with no hits has many different phases. Use
      // explicit phase loops to count all of them and recover the first.
      const aq=a%q,vq=v%q,ap=a%p,vp=v%p;
      let leftMax=0,rightMax=0;
      for(let c=0;c<q;c++)if(c!==aq&&c!==vq)leftMax=Math.max(leftMax,bits[leftMasks[c]]);
      for(let d=0;d<p;d++)if(d!==ap&&d!==vp)rightMax=Math.max(rightMax,bits[rightMasks[d]]);
      if(leftMax+rightMax<loss)continue;
      for(let c=0;c<q;c++){
        const firstMask=leftMasks[c],used=bits[firstMask];
        if(c===aq||c===vq||used>loss||used+rightMax<loss)continue;
        for(let d=0;d<p;d++){
          if(d===ap||d===vp||bits[firstMask|rightMasks[d]]!==loss)continue;
          const start=a+Q*phases[c*p+d];
          if(span>row.span){row.span=span;row.count=0;row.first=Infinity;}
          row.count++; row.first=Math.min(row.first,start);
        }
      }
    }
    n++;
  }
  const block=new Uint8Array(65536);
  for(let low=0;low<Q;low+=block.length){
    const len=Math.min(Q-low,block.length);
    block.fill(1,0,len);
    for(const f of primes)for(let i=(f-low%f)%f;i<len;i+=f)block[i]=0;
    for(let i=0;i<len;i++)if(block[i])append(low+i);
  }
  if(n!==phi)throw Error("old totient mismatch");
  for(let i=0;i<M;i++)append(first[i%phi]+(1+Math.floor(i/phi))*Q);
  if(maximumSpan>6*Math.min(q,p))throw Error("two-hit per prime bound unavailable");
  return {primes,new_primes:[q,p],Q,phi,child_modulus:Q*q*p,
          child_totient:phi*(q-1)*(p-1),maximum_old_rank:M,
          maximum_old_span:maximumSpan,per_prime_deletion_cap:2,answer:answers};
}

const base=[2,3,5,7,11,13,17], through19=[...base,19], through23=[...through19,23];
const results=[primeLift(through19,23,[1,6,7,8],4),doubleLift(base,19,23,[1,6,7,8]),primeLift(through23,29,[1,7,8],3),doubleLift(through19,23,29,[1,7,8]),doubleLift(through23,29,31,[1,8,9,10])];
for (const [a,b] of [[0,1],[2,3]]) if (JSON.stringify(results[a].answer)!==JSON.stringify(results[b].answer)) throw Error("independent lifts disagree");
process.stdout.write(JSON.stringify(results,null,2)+"\n");
