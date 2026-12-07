// Replay the three sharpness constructions with exact modular power-sum triples.
function demand(condition, message) { if (!condition) throw Error(message); }
function prime(n) { for(let d=2; d*d<=n; d++) if(n%d===0)return false; return n>=2; }
function nextPrime(n) { while(!prime(++n)){} return n; }
function verify(row, Q) {
  const n=row.length, count=n*(n+1)*(n+2)/6, seen=new Float64Array(count);
  demand(Q**3 < Number.MAX_SAFE_INTEGER, "exact coordinate packing");
  const moments=row.map(x=>[x,x*x%Q,((x*x%Q)*x)%Q]);
  let at=0;
  for(let i=0;i<n;i++)for(let j=i;j<n;j++)for(let k=j;k<n;k++) {
    const a=moments[i], b=moments[j], c=moments[k];
    seen[at++]=(a[0]+b[0]+c[0])%Q+Q*((a[1]+b[1]+c[1])%Q)+Q*Q*((a[2]+b[2]+c[2])%Q);
  }
  seen.sort();
  for(let i=1;i<count;i++)demand(seen[i-1]!==seen[i],"nontrivial modular triple collision");
  return {Q,n,count};
}
function squares(p) {
  let digits=[];
  for(let candidate=0;candidate<p;candidate++) {
    const ds=digits.concat([candidate]), hits=new Set();
    for(let j=0;j<ds.length;j++)for(let k=j;k<ds.length;k++)for(let l=k;l<ds.length;l++)
      hits.add((ds[j]+ds[k]+ds[l])%p);
    if(hits.size===ds.length*(ds.length+1)*(ds.length+2)/6)digits=ds;
  }
  const row=[];
  for(let a=0;a<p;a++)for(let b of digits)row.push(a+p*b);
  return verify(row,p*p);
}
function cubes(p) {
  const row=[];
  for(let a=0;a<p;a++)for(let b=0;3*b<p;b++)row.push(a+p*b+p*p*((b**3)%p));
  return verify(row,p**3);
}
function quadrangle(s) {
  const mod=x=>(x%s+s)%s, points=[], rows=[];
  for(let i=1;i<s**4;i++) {
    const v=Array.from({length:4},(_,j)=>Math.floor(i/s**j)%s);
    if(v.find(Boolean)===1)points.push(v);
  }
  const index=new Map(points.map((p,i)=>[p.join(","),i]));
  const normalize=v=>{const x=v.find(Boolean);let inv=1;while(mod(inv*x)!==1)inv++;
                      return v.map(a=>mod(a*inv));};
  const lines=new Map();
  for(let i=0;i<points.length;i++)for(let j=i+1;j<points.length;j++) {
    const a=points[i], b=points[j];
    if(mod(a[0]*b[1]-a[1]*b[0]+a[2]*b[3]-a[3]*b[2])!==0)continue;
    const line=[i];
    for(let u=0;u<s;u++) {
      const p=normalize(b.map((v,k)=>mod(v+u*a[k])));
      line.push(index.get(p.join(",")));
    }
    line.sort((a,b)=>a-b);lines.set(line.join(","),line);
  }
  const L=(s+1)*(s*s+1), P=nextPrime(L), R=nextPrime(P);
  demand(points.length===L && lines.size===L,"symplectic quadrangle sides");
  let lineIndex=0;
  for(const line of lines.values()) {
    for(const point of line){
      let t=point;
      while(t%R!==lineIndex)t+=P;
      rows.push(t);
    }
    lineIndex++;
  }
  demand(rows.length===L*(s+1),"incidence count");
  return verify(rows,P*R);
}
const receipt={squares:[11,19,31].map(squares),cubes:[7,11,17,23].map(cubes),
  squarefree:[2,3].map(quadrangle)};
console.log(JSON.stringify(receipt));
