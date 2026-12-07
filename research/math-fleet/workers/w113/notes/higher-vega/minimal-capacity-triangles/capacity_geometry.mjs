// The original polytope replay also verifies all 9,143,936 input triangles.
// This module provides the same integer vertex and physical-half routines for
// independent full-dimensional checks. The exact routines have no file I/O.
export function weightPoly(adj,mask,num=2,den=5){
  const sites=adj.map((_,i)=>i).filter(i=>mask>>i&1),n=sites.length;
  const ind=s=>sites.every(i=>!(s>>i&1)||!(adj[i]&s));
  const sets=[];for(let s=mask;s;s=(s-1)&mask)if(ind(s)&&sites.every(i=>(s>>i&1)||(s&adj[i])))sets.push(s);
  sets.sort((a,b)=>a-b);
  const rows=sites.map((_,i)=>sites.map((_,j)=>i===j?1:0)).concat(sets.map(s=>sites.map(i=>num-den*(s>>i&1))));
  const gcd=(a,b)=>b===0?Math.abs(a):gcd(b,a%b);
  const normalize=x=>{if(x.some(v=>!Number.isSafeInteger(v)))throw Error("vertex arithmetic");let g=x.reduce(gcd,0);return x.map(v=>v/g);};
  const dot=(r,x)=>r.reduce((s,b,i)=>s+b*x[i],0);
  const pop=x=>{let n=0;while(x){x&=x-1n;n++;}return n;};
  const rankCache=new Map();
  const bgcd=(a,b)=>b===0n?(a<0n?-a:a):bgcd(b,a%b);
  function rank(m){
    if(rankCache.has(m))return rankCache.get(m);
    const r=rows.filter((_,i)=>(m>>BigInt(i))&1n).map(v=>v.map(BigInt));let h=0;
    for(let j=0;j<n&&h<r.length;j++){
      let k=h;while(k<r.length&&r[k][j]===0n)k++;if(k===r.length)continue;
      [r[h],r[k]]=[r[k],r[h]];const row=r[h],c=row[j];
      for(let i=h+1;i<r.length;i++){const q=r[i][j];if(q===0n)continue;
        for(let l=j;l<n;l++)r[i][l]=c*r[i][l]-q*row[l];
        const g=r[i].reduce(bgcd,0n);if(g>1n)for(let l=j;l<n;l++)r[i][l]/=g;
      }h++;
    }
    rankCache.set(m,h);return h;
  }
  let v=sites.map((_,i)=>({x:sites.map((_,j)=>Number(i===j)),a:(1n<<BigInt(n))-1n-(1n<<BigInt(i))}));
  const rounds=[];
  for(let j=n;j<rows.length;j++){
    
    const pos=[],neg=[],out=new Map();
    for(const z of v){
      const d=dot(rows[j],z.x);if(d<0){neg.push([z,-d]);continue;}
      if(d===0)z.a|=1n<<BigInt(j);else pos.push([z,d]);
      out.set(z.x.join(','),z);
    }
    for(const [a,da] of pos)for(const [b,db] of neg){
      const common=a.a&b.a;if(pop(common)<n-2||rank(common)!==n-2)continue;
      const x=normalize(a.x.map((q,i)=>q*db+b.x[i]*da)),key=x.join(',');
      if(!out.has(key))out.set(key,{x,a:common|(1n<<BigInt(j))});
    }
    v=[...out.values()];rounds.push(v.length);
  }
  return {sites,sets,vertices:v.map(z=>z.x),rounds};
}

export function rayHalves(adj,poly){
 const {sites,vertices}=poly;const n=sites.length,NB=sites.map(i=>sites.reduce((q,j,k)=>q|((adj[i]>>j&1)<<k),0));
 return vertices.map((v,ri)=>{
 const nz=v.map((x,i)=>x?i:-1).filter(i=>i>=0),m=nz.length,S=v.reduce((x,y)=>x+y,0),all=[];let min=1e20;
 for(let M=0;M<2**m;M++){let x=Array(n).fill(0),r=S;for(let j=0;j<m;j++)if(M>>j&1){x[nz[j]]=2*v[nz[j]];r-=2*v[nz[j]]}if(r<0)continue;
 const cs=r===0?[-1]:nz.filter(i=>x[i]===0&&2*v[i]>r);for(let k of cs){
 const y=x.slice();if(k!==-1)y[k]=r;const D=NB.map(N=>y.reduce((s,t,i)=>s+t*(N>>i&1),0));
 const e=y.reduce((s,t,i)=>s+t*D[i],0);if(!Number.isSafeInteger(50*e)||!Number.isSafeInteger(8*S*S)||y.some((z,i)=>z<0||z>2*v[i])||y.reduce((s,z)=>s+z,0)!==S)throw Error("physical corner arithmetic");min=Math.min(min,e);if(50*e>8*S*S)continue;
 all.push({x:y.map(t=>t/(2*S)),d:D.map(t=>t/(2*S)),val:e/(8*S*S),y});
 }}
 if(!all.length)throw Error('bad half not found '+ri);
 return {all,S,min:min/(8*S*S),nz:m};
 });}

export function triangulate(poly) {
  const {sites,sets,vertices}=poly, N=vertices.length;
  const total=vertices.map(v=>v.reduce((s,x)=>s+x,0));
  function vertexMask(contains) {
    let mask=0n;
    for(let i=0;i<N;i++) if(contains(vertices[i],i)) mask|=1n<<BigInt(i);
    return mask;
  }
  const zero=sites.map((_,k)=>vertexMask(v=>v[k]===0));
  const independent=sets.map(S=>vertexMask((v,i)=>{
    let mass=0;
    for(let j=0;j<sites.length;j++) if(S>>sites[j]&1) mass+=v[j];
    return 5*mass===2*total[i];
  }));
  const defining=zero.concat(independent), memo=new Map();
  function expand(face) {
    if(memo.has(face)) return memo.get(face);
    let apex=0;
    while(!(face>>BigInt(apex)&1n)) apex++;
    const sections=new Set();
    for(const F of defining) if(!(F>>BigInt(apex)&1n) && (F&face)) sections.add(F&face);
    const all=[...sections];
    const children=all.filter(x=>!all.some(y=>x!==y&&(x&y)===x));
    const size=children.length?children.reduce((sum,c)=>sum+expand(c).size,0):1;
    const item={apex,children,size};
    memo.set(face,item);
    return item;
  }
  const root=(1n<<BigInt(N))-1n;
  function simplex(index) {
    if(!Number.isInteger(index)||index<0||index>=expand(root).size) throw Error('simplex index');
    let face=root;
    const points=[];
    while(true) {
      const current=expand(face);
      points.push(current.apex);
      if(!current.children.length) break;
      for(const c of current.children) {
        const count=expand(c).size;
        if(index<count) {face=c;break;}
        index-=count;
      }
    }
    if(points.length!==sites.length) throw Error('incorrect simplex dimension');
    return points;
  }
  function zeroFacet(site) {
    const top=expand(root),f=zero[sites.indexOf(site)],j=top.children.indexOf(f);
    if(j<0) throw Error('coordinate section is not an opposite facet');
    return {first:top.children.slice(0,j).reduce((s,c)=>s+expand(c).size,0),size:expand(f).size};
  }
  return {simplex,zeroFacet,size:expand(root).size};
}
export function midpoint(a,b) {
  const sum=v=>v.reduce((s,x)=>s+x,0);
  const sa=sum(a),sb=sum(b),v=a.map((x,j)=>x*sb+b[j]*sa);
  if(!v.every(Number.isSafeInteger)) throw Error('midpoint overflow');
  const gcd=(x,y)=>y?gcd(y,x%y):x;
  const g=v.reduce(gcd,0);
  return v.map(x=>x/g);
}
