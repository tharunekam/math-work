"use strict";
function audit() {
  const q=61, b=20;
  const row=[0,6,14,23,47,68,120,252,324,540,941,1556,2027,2723,3128,3746,4860,5586,6582,7826];
  const X=row.map(a=>[a%b,Math.floor(a/b)%b,Math.floor(a/b/b)]);
  const n=X.length, dirs=[];
  for(let a=0;a<q;a++)for(let b=0;b<q;b++)dirs.push([1,a,b]);
  for(let a=0;a<q;a++)dirs.push([0,1,a]);dirs.push([0,0,1]);
  function check(v,msg){if(!v)throw new Error(msg)}
  const triples=[],codes=new Set();
  for(let i=0;i<n;i++)for(let j=i;j<n;j++)for(let k=j;k<n;k++){
    const sum=X[i].map((v,c)=>(v+X[j][c]+X[k][c])%q);
    const key=sum.join(",");
    check(!codes.has(key),"collision in self chart");
    codes.add(key);
    triples.push([i,j,k,i===k?1:i===j||j===k?3:6]);
  }
  const N=BigInt(n),Q=BigInt(q),E=6n*N**3n-9n*N**2n+4n*N;
  let budget=0n,count=0,largest=0,strongest=0n;
  const highHistogram={};
  for(const d of dirs){
    const f=X.map(v=>(v[0]*d[0]+v[1]*d[1]+v[2]*d[2])%q);
    const m=new Int32Array(q),g=new Int32Array(q);
    for(const v of f)m[v]++;
    for(const [i,j,k,w] of triples)g[(f[i]+f[j]+f[k])%q]+=w;
    let m2=0,me=0,top=0;
    for(let i=0;i<q;i++){m2+=m[i]**2;me+=g[i]**2;top=Math.max(top,m[i])}
    const fourth=Q*BigInt(m2)-N**2n,sixth=Q*BigInt(me)-N**6n;
    check(fourth**3n<=(Q-1n)**2n*sixth,"line moment inequality");
    budget+=sixth;strongest=sixth>strongest?sixth:strongest;
    largest=Math.max(largest,top);
    if(top>=8)count++;
    highHistogram[top]=(highHistogram[top]||0)+1;
  }
  const target=Q**3n*E-N**6n;
  check(target===budget,"global energy allocation");
  return {prime:q,radix:b,row,modular_unordered_triples:codes.size,projective_directions:dirs.length,
    largest_plane_fibre:largest,directions_with_plane_at_least_eight:count,
    histogram_of_largest_plane_fibres:highHistogram,energy_off_origin:String(budget),
    largest_line_sixth:String(strongest),matched_checks:["all field triples unique","all per-line sixth-moment inequalities","exact global allocation"]};
}
if(typeof module!=="undefined"&&require.main===module)console.log(JSON.stringify(audit(),null,2));
