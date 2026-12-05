function auditCosets() {
  const order=12;
  const allowed=[1,2,3,4,6,12];
  const gcd=(a,b)=>b===0?a:gcd(b,a%b);
  const lcm=(a,b)=>a*b/gcd(a,b);
  const mod=(a,n)=>(a%n+n)%n;
  function template(spec) {
    const pts=[];
    for(const [r,k,o] of spec) for(let j=0;j<k;++j) pts.push([r,mod(o+j*order/k,order)]);
    return pts;
  }
  function estimate(A,B) {
    const fibers=new Map();
    for(const [r,a,x] of A) for(const [s,b,y] of B) {
      const key=Math.min(r,s)+','+Math.max(r,s);
      const d=fibers.get(key)||[];
      d.push([lcm(a,b),mod(y-x,order)]);
      fibers.set(key,d);
    }
    let total=0;
    for(const d of fibers.values()){
      total+=d[0][0];
      if(d.length===2){
        const [[a,x],[b,y]]=d;
        total+=b;
        if(mod((x-y)*lcm(a,b),order)===0) total-=gcd(a,b);
      }
    }
    return total;
  }
  function actual(A,B){
    const x=template(A),y=template(B),z=new Set();
    for(const [r,i] of x) for(const [s,j] of y)
      z.add((r*r+s*s)+'/'+(r*s)+'/'+mod(j-i,order));
    return [z.size,x.length*y.length];
  }
  function lower(A){
    let total=0;
    for(let i=0;i<A.length;++i) for(let j=i;j<A.length;++j)
      total+=Math.max(A[i][1],A[j][1]);
    return total;
  }
  const codes=[null];
  for(const k of allowed) for(let o=0;o<order/k;++o) codes.push([k,o]);
  const list=[];
  for(const u of codes) for(const v of codes){
    const A=[];
    if(u) A.push([1,...u]);
    if(v) A.push([3,...v]);
    list.push(A);
  }
  let pairs=0,edges=0,strict=0,equal=0;
  for(const A of list){
    const sizes=A.map(s=>s[1]);
    const chain=sizes.every(k=>sizes.every(l=>k%l===0||l%k===0));
    const aligned=A.map(([r,k])=>[r,k,0]);
    if((actual(aligned,aligned)[0]===lower(A))!==chain) throw Error('sharp profile criterion');
    for(const B of list){
      const [n,e]=actual(A,B);
      if(n!==estimate(A,B)) throw Error('rotation coset total');
      edges+=e;++pairs;
    }
    if(actual(A,A)[0]===lower(A)) ++equal; else ++strict;
  }
  return {angular_denominator:order,templates:list.length,pairs,exact_signature_pairs:edges,
    self_profiles_attaining_lower_bound:equal,self_profiles_strictly_above:strict};
}
console.log(JSON.stringify(auditCosets(), null, 2));
