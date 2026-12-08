function falling(n,r) {
  let z=1n;
  for(let i=0;i<r;i++)z*=BigInt(n-i);
  return z;
}
function moment(n,T,m,sizes) {
  const j=sizes.length;
  let out=0n;
  for(let bits=0;bits<(1<<j);bits++) {
    let ones=0,prod=1n;
    for(let i=0;i<j;i++) {
      const bit=(bits>>i)&1;
      ones+=bit;
      prod*=BigInt(bit*n-T)**BigInt(sizes[i]);
    }
    if(ones<=T&&j-ones<=n-T)out+=prod*falling(T,ones)*falling(n-T,j-ones);
  }
  return out*falling(n-j,m-j);
}
function census(p,O,s) {
  const m=1<<s,colors=new Uint8Array(p);
  for(const i of O)colors[i]=1;
  const masses=new Map,bins=[0n,0n,0n,0n];
  let sum=0n;
  for(let enc=0;enc<p**s;enc++) {
    let val=enc;const h=[], offsets=[0], blocks=new Map;
    for(let i=0;i<s;i++){h.push(val%p);val=Math.floor(val/p)}
    for(let i=0;i<s;i++)for(let j=0;j<(1<<i);j++)offsets.push((offsets[j]+h[i])%p);
    for(let e=0;e<m;e++){
      const x=offsets[e];
      if(!blocks.has(x))blocks.set(x,[]);
      blocks.get(x).push(e);
    }
    let first='',rank=0;
    for(const b of blocks.values())for(let i=1;i<b.length;i++){
      const z=b[0], w=b[i];
      let pos=0,neg=0;
      for(let j=0;j<s;j++){
        const c=((w>>j)&1)-((z>>j)&1);
        if(c===1)pos|=1<<j;
        if(c===-1)neg|=1<<j;
      }
      const key=[Math.min(pos,neg),Math.max(pos,neg)].join(',');
      if(!first){first=key;rank=1}
      else if(first!==key)rank=2;
    }
    const bin=rank===2?3:rank===0?0:h.includes(0)?1:2;
    if(bin===1&&[...blocks.values()].some(b=>b.length!==2))throw Error('rank-one axis masks');
    if(bin===2&&[...blocks.values()].filter(b=>b.length===1).length<m/2)throw Error('missing singleton');
    let bases=0;
    for(let x=0;x<p;x++){
      let inside=true;
      for(const a of blocks.keys())if(!colors[(x+a)%p]){inside=false;break}
      if(inside)bases++;
    }
    const mkey=bin+':'+[...blocks.values()].map(b=>b.length).sort((a,b)=>a-b).join(',');
    masses.set(mkey,(masses.get(mkey)||0n)+BigInt(bases));
    bins[bin]+=BigInt(bases);
    sum+=BigInt(bases);
  }
  return {masses,bins,sum};
}
function exact(p,O,T,s) {
  const n=O.length,m=1<<s;
  if(n<m)throw Error('reference joint denominator requires n>=m');
  const top=census(p,O,s),low=census(p,O,s-1);
  const den=BigInt(n)**BigInt(m)*falling(n,m)*BigInt(p)**BigInt(s+1),parts=[0n,0n,0n,0n];
  for(const [key,count] of top.masses){
    const [bin,shape]=key.split(':');
    parts[Number(bin)]+=count*moment(n,T,m,shape.split(',').map(Number));
  }
  const total=parts.reduce((a,b)=>a+b,0n);
  if(total<0n)throw Error('negative whole cube');
  const leading=BigInt(s)*(BigInt(T)*BigInt(n-T))**BigInt(m/2)*low.sum*falling(n,m);
  const residual=total-leading;
  if((residual<0n?-residual:residual)*BigInt(p*p)>BigInt(3*s+25)*9n**BigInt(s)*den)throw Error('finite bound');
  return {p,n,T,s,total,leading,residual,den,parts};
}
function brute(p,O,T,s) {
  const n=O.length,m=1<<s;let total=0n,subsets=0n;
  for(let mask=0;mask<(1<<n);mask++){
    let count=0;for(let j=0;j<n;j++)count+=(mask>>j)&1;
    if(count!==T)continue;
    const u=new Int32Array(p);
    for(let j=0;j<n;j++)u[O[j]]=n*((mask>>j)&1)-T;
    for(let a=0;a<p;a++) {
      const v=new Int32Array(p);
      for(let x=0;x<p;x++)v[x]=u[x]*u[(x+a)%p];
      if(s===2){
        const square=BigInt(v.reduce((y,z)=>y+z,0));total+=square*square;
      }else{
        for(let b=0;b<p;b++){
          let sum=0;for(let x=0;x<p;x++)sum+=v[x]*v[(x+b)%p];
          const square=BigInt(sum);total+=square*square;
        }
      }
    }
    subsets++;
  }
  return {subsets,total,den:subsets*BigInt(n)**BigInt(m)*BigInt(p)**BigInt(s+1)};
}
const output=[];
for(const p of [17,29,43]){
  const I=Math.floor(p/2),interval=Array.from({length:p-I},(_,j)=>(I+1+j)%p);
  const scattered=[...new Set(Array.from({length:p},(_,j)=>(j*j)%p))];
  for(const [name,O] of [['interval',interval],['quadratic-residues-and-zero',scattered]])for(const s of [2,3])for(const T of [...new Set([1,Math.floor(O.length/2),O.length-1])]){
    const e=exact(p,O,T,s);let subsets=0;
    if(p===17){
      const d=brute(p,O,T,s);if(e.total*d.den!==d.total*e.den)throw Error('direct mismatch');
      subsets=Number(d.subsets);
    }
    output.push({...e,shape:name,enumerated:subsets});
  }
}
console.log(JSON.stringify(output,(_,v)=>typeof v==='bigint'?v.toString():v,2));
