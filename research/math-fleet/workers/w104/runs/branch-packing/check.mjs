// Compare the real-fiber reconstruction with every ambient derivative on every unit monomial.
function gcd(a,b) {
  while(b) [a,b]=[b,a%b];
  return a;
}
function ensure(b) {if(!b) throw Error("finite-field verification failed");}
function census(m,modulo) {
  const q=2**m,size=q*q,N=size-1;
  const logs=new Int32Array(size), exp=new Int32Array(2*N);
  logs.fill(-1);
  let z=1;
  for(let i=0;i<N;++i) {
    ensure(logs[z]===-1); logs[z]=i; exp[i]=exp[i+N]=z;
    z<<=1;if(z&size)z^=modulo;
  }
  ensure(z===1);
  const power=(x,d)=>x===0?0:exp[(logs[x]*d)%N];
  const product=(x,y)=>x&&y?exp[logs[x]+logs[y]]:0;
  const ratio=(x,y)=>x?exp[logs[x]-logs[y]+N]:0;
  const base=[],traceOne=[];
  for(let x=0;x<size;++x) {
    const T=x^power(x,q);
    if(!T)base.push(x);
    if(T===1 && !(x&1)) traceOne.push([x,ratio(1,power(x,q+1))]);
  }
  const val=new Int32Array(size),initial=new Int32Array(size),full=new Int32Array(size),predicted=new Int32Array(size);
  let units=0,checkedEdges=0,realPass=0;
  for(let d=1;d<N;++d) {
    if(gcd(d,N)!==1)continue;
    ++units;
    for(let x=0;x<size;++x) val[x]=power(x,d);
    const diff=x=>val[x]^val[x^1];
    initial.fill(0);full.fill(0);
    for(const x of base)++initial[diff(x)];
    const byG=new Map();
    for(const item of traceOne) {
      const g=diff(item[0]);initial[g]+=2;
      if(!byG.has(g))byG.set(g,[]);
      byG.get(g).push(item);
    }
    predicted.set(initial);
    for(const [g,items] of byG) for(let i=0;i<items.length;++i) for(let j=i+1;j<items.length;++j) {
      const [v,h]=items[i],[v2,k]=items[j],w=v^v2,B=val[v]^val[v2];
      const b=ratio(B,val[w]),c=ratio(B^g,val[w^1]);
      ensure(b&&c&&power(b,q)===b&&power(c,q)===c);
      ensure(product(b,c)===diff(ratio(h,h^k)));
      predicted[b]+=4;predicted[c]+=4;++checkedEdges;
    }
    for(let x=0;x<size;++x) ++full[diff(x)];
    let maximum=0;
    for(const b of base) {ensure(full[b]===predicted[b]);maximum=Math.max(maximum,full[b]);}
    if(maximum<=4)++realPass;
  }
  return {m,units,checkedEdges,realPass};
}
for(const [m,p] of [[2,0x13],[3,0x43],[4,0x11d],[5,0x409],[6,0x1053]]) console.log(JSON.stringify(census(m,p)));
