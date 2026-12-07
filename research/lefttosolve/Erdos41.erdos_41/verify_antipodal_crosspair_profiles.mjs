function power(a,n,p) {
  let r=1;
  for (;n;n=Math.floor(n/2),a=a*a%p) if(n%2) r=r*a%p;
  return r;
}
function generator(p) {
  for(let g=2;g<p;g++) {
    let a=g,k=1;
    while(a!==1) {a=a*g%p;k++;}
    if(k===p-1) return g;
  }
  throw Error("nonprime");
}
function center(a,p) {return a>Math.floor(p/2)?a-p:a;}
function split(a,D) {
  let lo=((a%D)+D)%D;
  if(lo>D/2) lo-=D;
  return [(a-lo)/D,lo];
}
function odd(n) { const k=Math.floor(n); return k%2?k:k-1; }
function row(p,s) {
  const g=generator(p),out=[],q=8*p,B=16*p;
  const small=s<=64*p, D=odd(1+s/(small?32:32*q));
  const H=16*(1+Math.ceil(p/D));
  for(let e=0,t=1;e<p-1;e++,t=t*g%p) {
    const u=center(t,p),v=center(power(t,p-2,p),p);
    const z=Math.floor(e/2), bit=e%2;
    const [hi,lo]=split(small?v:u,D);
    const x=small?lo+s*(z+B*(hi+H*(u+8*p*bit)))
                 :v+q*lo+s*(z+B*(hi+H*bit));
    out.push(x);
  }
  return out;
}
function audit(p,s) {
  const A=row(p,s),n=A.length,M=n/2;
  const vals=new Set(),pairs=new Map();
  for(let i=0;i<n;i++) for(let j=i;j<n;j++) {
    const sum=A[i]+A[j];
    if(pairs.has(sum)) throw Error("pair repeat");
    pairs.set(sum,[i,j]);
    for(let k=j;k<n;k++) {
      const t=sum+A[k];
      if(vals.has(t)) throw Error("triple repeat");
      vals.add(t);
    }
  }
  const S=A[0]+A[M];
  for(let i=0;i<M;i++) if(A[i]+A[i+M]!==S+i*s) throw Error("cross interval");
  for(let k=1;k<=2*p;k++) {
    let count=0;
    for(const [sum,[a,b]] of pairs) {
      const other=pairs.get(sum+k*s);
      if(!other) continue;
      count++;
      const [c,d]=other;
      if(b-a!==M || d-c!==M || new Set([a,b,c,d]).size!==4)
        throw Error("non-antipodal incidence");
    }
    if(count!==Math.max(0,M-k)) throw Error("incorrect discrepancy count");
  }
  const sorted=[...pairs.keys()].sort((a,b)=>a-b);
  for(let i=1;i<sorted.length;i++)
    if(4*(sorted[i]-sorted[i-1])<Math.min(p,s)) throw Error("insufficient separation");
  return vals.size;
}
let cases=0,triples=0,integerDisplacements=0;
for(const p of [7,11,19,31,43,59,67,83,103,127])
  for(const s of new Set([1,3,9,p-1,p,2*p,Math.min(p*p,64*p-1),Math.min(p*p,64*p+1),p*p]))
    {triples+=audit(p,s);cases++;integerDisplacements+=2*p;}
console.log(JSON.stringify({cases,triples,integerDisplacements}));
