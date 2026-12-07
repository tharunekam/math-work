// Independent coefficient expansion. An unordered monomial is indexed by the
// product of a different prime per hue, independently of the generator's basis.
export function check(pattern,system,additionalCount=0) {
  const primes=[2,3,5,7,11,13];
  const mono=x=>x.reduce((a,b)=>a*primes[b],1),one=()=>new Map([[1,1n]]);
  const add=(p,k,v)=>{const n=(p.get(k)||0n)+v;if(n)p.set(k,n);else p.delete(k)};
  const combine=(p,a,q)=>{for(const [m,c]of q)add(p,m,a*c)};
  const times=(a,b)=>{const out=new Map;for(const [i,x]of a)for(const[j,y]of b)add(out,i*j,x*y);return out};
  const arr=x=>{const p=new Map;for(const[m,c]of x)add(p,mono(m),BigInt(c));return p};
  function entry(o,i,j){const a=new Map;for(const[u,v,sgn]of[[o,i,1n],[o,j,1n],[i,j,-1n]]){if(u===v)continue;let l=Math.min(u,v),h=Math.max(u,v);const col=pattern[l*(19-l)/2+h-l-1];add(a,primes[col],sgn)}return a;}
  function minor([o,r,s]){const p=new Map;
    for(let a=0;a<3;a++)for(let b=0;b<3;b++)if(b!==a){const c=3-a-b;const sign=((a>b)+(a>c)+(b>c))%2===0?1n:-1n;
      combine(p,sign,times(entry(o,r[0],s[a]),times(entry(o,r[1],s[b]),entry(o,r[2],s[c]))));}return p;}
  const bank=system.minors.map(minor),known=[];const d=system.field_degrees.reduce((a,b)=>a+b,0),k=system.palette;
  if(system.equations.length!==k+k*(k+1)/2-2*d+additionalCount)throw Error("Incomplete field relation inventory");
  for(const e of system.equations){const a=arr(e.target);let lhs=a;for(const[i,j]of e.nonzero){if(i===j||!Number.isInteger(i)||i<0||i>=k||(j!==null&&(!Number.isInteger(j)||j<0||j>=k)))throw Error("Invalid nonzero factor");const f=new Map([[primes[i],1n]]);if(j!==null)f.set(primes[j],-1n);lhs=times(lhs,f);}
    const diff=new Map;if(BigInt(e.scale)===0n)throw Error("Zero scale");combine(diff,BigInt(e.scale),lhs);
    for(const [source,i,pow,coeff]of e.combination){const ref=(source===0?bank:known)[i];if(!ref)throw Error("Missing precursor");combine(diff,-BigInt(coeff),times(ref,new Map([[mono(pow),1n]])));}
    if(diff.size)throw Error("Coefficient mismatch at equation "+known.length);known.push(a);
  }return true;
}
