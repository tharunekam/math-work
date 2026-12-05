function primeTables(p,d) {
  const size=p**d;
  for(let code=1;code<size;code++) {
    if(code%p===0) continue;
    let tmp=code; const f=[];
    for(let k=0;k<d;k++){f.push(tmp%p);tmp=Math.floor(tmp/p);}
    let x=1; const seq=[];
    do {
      seq.push(x);
      const top=Math.floor(x/p**(d-1)); let v=0,old=x;
      for(let k=0;k<d;k++) {
        const prev=k===0?0:old%p;
        if(k>0) old=Math.floor(old/p);
        v+=((prev-top*f[k])%p+p)%p*p**k;
      }
      x=v;
    } while(x!==1);
    if(seq.length===size-1) return [seq,new Map(seq.map((x,i)=>[x,i]))];
  }
  throw Error('primitive polynomial');
}

function check(ok, message) { if (!ok) throw Error(message); }
const mod=(x,n)=>(x%n+n)%n;
const pop=x=>{let k=0;while(x){k++;x&=x-1;}return k;};
function patterns(sites,M,visit) {
  const edges=new Map();
  for (const x of sites) for (const y of sites) if (x!==y) {
    const h=mod(y-x,M);
    if(!edges.has(h))edges.set(h,[]);
    edges.get(h).push(x);
  }
  for (const [h,lower] of edges) {
    const diffs=new Map();
    for (const x of lower) for(const y of lower) if(x!==y) {
      const d=mod(y-x,M), previous=diffs.get(d)||[];
      for (const z of previous) visit(x,h,d,mod(z-x,M));
      previous.push(x);diffs.set(d,previous);
    }
  }
}
function arithmetic4(sites,M,visit) {
  const S=new Set(sites);
  for(const x of sites) for(const y of sites) if(x!==y) {
    const d=mod(y-x,M);
    if(S.has(mod(x+2*d,M))&&S.has(mod(x+3*d,M)))visit(x,d,d,d);
  }
}
function cube(x,h,d,g,M) {
  return [x,x+h,x+d,x+g,x+h+d,x+h+g,x+d+g,x+h+d+g].map(y=>mod(y,M));
}
function forbiddenExtremum(m,bad) {
  let best=0;
  for(let z=0;z<1<<m;z++) {
    const n=pop(z);
    if(n>best&&!bad.some(w=>(w&z)===w))best=n;
  }
  return best;
}
function model(p,s) {
  const q=p**s,d=4*s,[seq,lg]=primeTables(p,d),M=(q**4-1)/(q-1),gap=q*q+1,m=q+1;
  function add(a,b) {
    if(p===2)return a^b;
    let z=0;
    for(let i=0;i<d;i++) {
      z+=((a%p+b%p)%p)*p**i;a=Math.floor(a/p);b=Math.floor(b/p);
    }
    return z;
  }
  const F=[0,...Array.from({length:q-1},(_,i)=>seq[i*M])];
  const out=[];
  for(const e of [1,2,3].filter(e=>e%gap)) {
    const pts=[0,...F.map(x=>lg.get(add(seq[e],x))%M)],pair=new Map(),fib=new Map();
    for(let i=0;i<m;i++)for(let j=i;j<m;j++){
      const y=(pts[i]+pts[j])%M,k=y%gap;
      check(!pair.has(y),'Singer pair collision');pair.set(y,(1<<i)|(1<<j));
      if(!fib.has(k))fib.set(k,[]);fib.get(k).push(y);
    }
    const [[center,dist]]=Array.from(fib.entries()).filter(([k,S])=>S.length>1);
    const r=dist.filter(x=>pop(pair.get(x))===1).length,B=dist.map(x=>(x-center)/gap),index=new Map(B.map((x,i)=>[x,i]));
    const row={q,e,loops:r};
    for(const [name,enumerate] of [['cube',patterns],['ap4',arithmetic4]]) {
      const Aforbid=new Set(), Bforbid=new Set();
      enumerate([...pair.keys()],M,(x,h,d,g)=>{
        let word=0;
        for(const y of cube(x,h,d,g,M)){
          check(y%gap===center,'forbidden configuration outside central coset');word|=pair.get(y);
        }
        Aforbid.add(word);
      });
      enumerate(B,m,(x,h,d,g)=>{
        let word=0;
        for(const y of cube(x,h,d,g,m))word|=1<<index.get(y);
        Bforbid.add(word);
      });
      const R=forbiddenExtremum(B.length,[...Bforbid]),extremum=forbiddenExtremum(m,[...Aforbid]);
      check(extremum===(m-r)/2+R,'exact transfer');
      if(name==='cube'){
        const sidon=Math.floor((1+Math.sqrt(4*m-3))/2);
        check(R*(R-1)<=(m-1)*sidon,'nested difference bound');
      }
      row[name]=[R,extremum];
    }
    out.push(row);
  }
  return out;
}
function paraboloid(p) {
  const squares=new Set(Array.from({length:p},(_,i)=>i*i%p));
  let nu=1;while(squares.has(nu))nu++;
  const radix=2*p+1,U=[];
  for(let x=0;x<p;x++)for(let y=0;y<p;y++){
    const z=mod(x*x-nu*y*y,p);U.push(x+radix*y+radix*radix*z);
  }
  const M=4*Math.max(...U)+1;
  patterns(U,M,()=>{throw Error('anisotropic paraboloid has a cube');});
  return {p,M,size:U.length};
}
const fs=[[2,1],[3,1],[2,2],[5,1],[7,1],[2,3],[3,2],[11,1],[13,1]];
const results=fs.flatMap(([p,s])=>model(p,s));
console.log(JSON.stringify({results,paraboloids:[3,5,7,11,13,17].map(paraboloid)},null,2));
