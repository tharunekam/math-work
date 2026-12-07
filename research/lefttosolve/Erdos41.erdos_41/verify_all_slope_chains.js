'use strict';
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function configure(p,q,L,h){
  const C=Array.from({length:L+1},(_,i)=>BigInt(p)**BigInt(i)*BigInt(q)**BigInt(L-i));
  const indices=[], sums=new Map(), relations=new Set(); let examined=0,collisions=0;
  function visit(start){
    ++examined;
    const sum=indices.reduce((z,i)=>z+C[i],0n);
    const previous=sums.get(sum)||[];
    for(const old of previous){
      ++collisions;
      const d=C.map(()=>0); for(const i of indices)++d[i];for(const i of old)--d[i];
      const i=d.findIndex(t=>t!==0), j=d.findLastIndex(t=>t!==0);
      const sign=Math.sign(d[i]);
      if(j<=i || sign*d[i]!==p || sign*d[j]!==-q ||
         d.slice(i+1,j).some(v=>sign*v!==p-q))throw Error('unclassified '+[p,q,L,h,d]);
      relations.add(i+','+j);
    }
    previous.push(indices.slice());sums.set(sum,previous);
    if(indices.length===h) return;
    for(let i=start;i<C.length;++i){indices.push(i);visit(i);indices.pop();}
  }
  visit(0);
  let predicted=0;
  for(let a=0;a<L;++a) for(let j=a+1;j<=L;++j) if(q+(j-a)*(p-q)<=h){
    if(!relations.has(a+','+j)) throw Error('missing consecutive relation');
    ++predicted;
  }
  if(predicted!==relations.size)throw Error('unpredicted consecutive relation');
  return {examined,collisions,primitive:predicted};
}
function bThree(A){
  const sums=new Set();for(let i=0;i<A.length;++i)for(let j=i;j<A.length;++j)
    for(let k=j;k<A.length;++k){const s=A[i]+A[j]+A[k];if(sums.has(s))return false;sums.add(s);}
  return true;
}
function verifyMatching(A,p,q,T){
  const target=new Set(T), matched=new Map(), used=new Set(); let edges=0;
  for(const x of A)for(const y of A)if(target.has(p*x-q*y))++edges;
  const N=A.length,V=A[N-1]-A[0],W=Math.max(...T)-Math.min(...T);
  const d=Math.min(N,N-edges+T.length*(T.length-1));
  if(d<0)throw Error('negative deficit');
  // An arbitrary greedy maximal matching need not realize the union-bound estimate.
  // First choose one edge per source; then eliminate repeated destinations.
  const perSource=new Map();
  for(const x of A)for(const y of A)if(target.has(p*x-q*y)&&!perSource.has(x))perSource.set(x,y);
  for(const [x,y] of perSource)if(!used.has(y)){matched.set(x,y);used.add(y);}
  if(matched.size<N-d)throw Error('discard bound');
  let paths=0;
  for(let j=1;j<=4;++j){
    const U=(p-q)*q**j*V+(p**j-q**j)*W, den=(p-q)*p**j;
    const k=Math.max(0,N-j*d);
    if(k*(k+1)*(k+2)*den>6*(3*U+den))throw Error('rank-price bound');
    const starts=[],byComposite=new Map();
    for(const x of A){
      let y=x;
      for(let t=0;t<j&&y!==undefined;++t)y=matched.get(y);
      if(y===undefined)continue;
      ++paths;starts.push(x);
      const c=p**j*x-q**j*y;
      const cell=byComposite.get(c)||[];cell.push(x);byComposite.set(c,cell);
    }
    if(starts.length<k)throw Error('too few paths');
    if(starts.length&&(starts.at(-1)-starts[0])*den>U)throw Error('price interval missed');
    for(const points of byComposite.values())
      if((points.at(-1)-points[0])*p**j>q**j*V)throw Error('word support outside window');
  }
  return paths;
}
function verify(){
  let families=0,examined=0,collisions=0,primitive=0;
  for(let h=2;h<=8;++h)for(let p=2;p<=h+2;++p)for(let q=1;q<p;++q){
    if(gcd(p,q)!==1||p+q<=h)continue;
    for(let L=1;L<=6;++L){const r=configure(p,q,L,h);++families;examined+=r.examined;collisions+=r.collisions;primitive+=r.primitive;}
  }
  let rows=0,palettes=0,paths=0;
  for(let mask=1;mask<(1<<14);++mask){
    const A=Array.from({length:14},(_,i)=>i).filter(i=>mask&(1<<i));
    if(!bThree(A))continue;
    ++rows;
    for(const [p,q] of [[2,1],[3,2],[5,2],[9,1]]){
      const counts=new Map();
      for(const x of A)for(const y of A){const n=p*x-q*y;counts.set(n,1+(counts.get(n)||0));}
      const top=[...counts.keys()].sort((i,j)=>counts.get(j)-counts.get(i)||i-j);
      for(const T of [top.slice(0,1),top.slice(0,2),top.slice(0,3),[0,1,2],[100,102]]){
        ++palettes;paths+=verifyMatching(A,p,q,T);
      }
    }
  }
  return {command:'node verify_all_slope_chains.js',families,examined,collisions,primitive,rows,palettes,paths};
}
if(typeof module!=='undefined' && require.main===module)process.stdout.write(JSON.stringify(verify(),null,2)+'\n');
