'use strict';
function mod(a,m) {const r=a%m;return r<0n?r+m:r;}
function inverse(a,m) {
  let r=a,s=m,u=1n,v=0n;
  while(s) {const q=r/s;[r,s]=[s,r%s];[u,v]=[v,u-q*v];}
  if(r!==1n) throw Error('non-coprime components');
  return mod(u,m);
}
function power(a,e,m) {
  let r=1n;
  while(e) {if(e&1n)r=r*a%m;a=a*a%m;e>>=1n;}
  return r;
}
function components() {
  const cyclotomic=new Map(),nodes=[];
  for(let d=1;d<=1296;++d) {
    if(1296%d) continue;
    let v=3n**BigInt(d)-1n;
    for(const [f,phi] of cyclotomic) if(d%f===0) v/=phi;
    cyclotomic.set(d,v);
    if(d%8!==0) continue;
    let q=v;
    while(q%2n===0n) q/=2n;
    let r=power(3n,BigInt(d/8),q), inv6=inverse(6n,q);
    const roots=[1n,3n,5n,7n].map(j=>inv6*power(r,j,q)%q);
    if(new Set(roots.map(String)).size!==4 ||
       roots.some(a=>(6n*a)**4n%q!==q-1n)) throw Error('root mismatch');
    nodes.push({d,q,roots});
  }
  return nodes;
}
function sweep() {
  const nodes=components(), low=33333333333n;
  let subsets=0,classes=0;
  const candidates=[];
  // Build one subset at a time to keep memory bounded.
  for(let mask=1;mask<(1<<nodes.length);++mask) {
    const ids=[], terms=[];
    let D=1n;
    for(let i=0;i<nodes.length;++i) if(mask&(1<<i)) {ids.push(i); D*=nodes[i].q;}
    if(D<=low) continue;
    for(const i of ids) {
      const {q,roots}=nodes[i], M=D/q,B=M*inverse(M%q,q);
      terms.push(roots.map(r=>B*r%D));
    }
    ++subsets;
    function walk(j,x) {
      if(j===terms.length) {
        const L=x%D;
        ++classes;
        if(L<=low||(D-1n)%L!==0n) return;
        const k=6n*L,N=k**4n+1n;
        if(N%D!==0n || D>=N) throw Error('bad divisor');
        candidates.push({indices:ids.map(i=>nodes[i].d),L:L.toString(),D:D.toString(),
          k:k.toString(),residue:power(3n,N-1n,N).toString()});
        return;
      }
      for(const u of terms[j]) walk(j+1,x+u);
    }
    walk(0,0n);
  }
  return {components:nodes.map(u=>[u.d,u.q.toString()]),subsets,classes,candidates};
}

if(require.main===module) console.log(JSON.stringify(sweep(),null,2));
