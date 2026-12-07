function crossTriangle(){
  const pins=[[0,0],[1,0],[0,1],[1,-1]],forms=[];
  for(const [x,y] of pins)for(let j=0;j<3;j++){
    const H=2*x+y,J=x+2*y;
    forms.push([-x,-y, j===1?-H:j===2?-J:0, j===1?-J:j===2?H-J:0, +(j===1),+(j===2),x*x+x*y+y*y+(j!==0)]);
  }
  const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
  function prim(v){if(v.some(x=>!Number.isSafeInteger(x)))throw Error('unsafe');const g=v.reduce(gcd,0);return g?v.map(x=>x/g):v}
  function insert(basis,row){let v=row;for(let j=0;j<6;j++){if(!v[j])continue;if(basis[j]){const a=basis[j][j],b=v[j];v=prim(v.map((x,k)=>a*x-b*basis[j][k]));continue}
      const B=[...basis];B[j]=v;return B}
    return v[6]?null:basis;
  }
  function canonical(B){const rows=B.map(q=>q&&[...q]);for(let j=5;j>=0;j--)if(rows[j])for(let i=0;i<j;i++)if(rows[i]&&rows[i][j]){
    const a=rows[j][j],b=rows[i][j];rows[i]=prim(rows[i].map((x,k)=>a*x-b*rows[j][k]))}
    return rows.map((q,i)=>q&&q.map(x=>x*Math.sign(q[i])));
  }
  const groups=new Map(),stats={equation_consistent_partition_leaves:0,rational_linear_flats:0};let max=0;
  function enumerate(i,refs,B){if(i===12){stats.equation_consistent_partition_leaves++;const r=canonical(B),key=JSON.stringify(r);if(!groups.has(key))groups.set(key,r);return}
    for(const j of refs){const next=insert(B,forms[i].map((x,k)=>x-forms[j][k]));if(next)enumerate(i+1,refs,next)}
    if(refs.length<3)enumerate(i+1,[...refs,i],B);
  }
  enumerate(0,[],Array(6).fill(null));stats.rational_linear_flats=groups.size;
  const byRank={},families=[],actual=[];
  for(const B of groups.values()){const rank=B.filter(Boolean).length;byRank[rank]=(byRank[rank]||0)+1;if(rank<6){families.push(B);continue}
    const den=B.reduce((acc,r,i)=>acc/gcd(acc,r[i])*r[i],1),[a,b,u,v,c,d]=B.map((r,i)=>-r[6]*(den/r[i]));const valid=u*u+u*v+v*v===den*den&&a*u+b*v===c*den&&-a*v+b*(u+v)===d*den;
    if(valid){const tx=2*a-b,ty=2*b-a;const Y=[[tx,ty],[tx+3*u,ty+3*v],[tx-3*v,ty+3*(u+v)]],D=3*den;
      const shared=Y.filter(([x,y])=>pins.some(([s,t])=>x===D*s&&y===D*t)).length;
      actual.push({numerators:Y,den:D,shared});
    }}
  return {stats,byRank,families,actual};
}
function checkLines(families){
  const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
  const trim=v=>{while(v.length&&v[v.length-1]===0)v.pop();if(!v.length)return [];const g=v.reduce(gcd,0)*Math.sign(v[v.length-1]);return v.map(x=>x/g)};
  const rem=(v,w)=>{let r=trim([...v]);while(r.length>=w.length){const n=r.length-w.length,a=r[r.length-1],b=w[w.length-1];r=trim(r.map((x,i)=>b*x-(i>=n?a*w[i-n]:0)))}return r};
  const pg=(v,w)=>{let x=trim([...v]),y=trim([...w]);while(y.length){let r=rem(x,y);x=y;y=r}return x};
  return families.map(B=>{const f=B.indexOf(null),D=B.reduce((a,v,i)=>v?a/gcd(a,v[i])*v[i]:a,1);
    const z=B.map((r,i)=>r?[-D*r[6]/r[i],-D*r[f]/r[i]]:[0,D]);
    const F=t=>{const [a,b,u,v,c,d]=z.map(([j,k])=>j+k*t);return [u*u+u*v+v*v-D*D,a*u+b*v-c*D,-a*v+b*(u+v)-d*D]};
    const v=F(0),w=F(1),y=F(-1),P=v.map((c,i)=>[2*c,w[i]-y[i],w[i]+y[i]-2*c]);
    return {free_index:f,common:pg(pg(P[0],P[1]),P[2])}
  })
}
function summary(){
  const z=crossTriangle(),lines=checkLines(z.families);
  if(lines.some(x=>x.common.length!==1))throw Error('unresolved family');
  const configurations=[...new Map(z.actual.map(v=>[JSON.stringify([...v.numerators].sort()),v])).values()];
  const outside=configurations.filter(v=>!v.shared),pins=[[0,0],[3,0],[0,3],[3,-3]];
  if(outside.some(x=>x.den!==3))throw Error('unexpected denominator');
  const counts={};for(let i=0;i<outside.length;i++)for(let j=0;j<i;j++){
    const S=[...pins,...outside[i].numerators,...outside[j].numerators],D={};
    for(let a=0;a<S.length;a++)for(let b=0;b<a;b++){const x=S[a][0]-S[b][0],y=S[a][1]-S[b][1],d=x*x+x*y+y*y;D[d]=(D[d]||0)+1}
    if(Object.keys(D).every(k=>[3,9,12,21,27].includes(+k))){const f=JSON.stringify(D);counts[f]=(counts[f]||0)+1}
  }return {stats:z.stats,ranks:z.byRank,pencil_gcds:lines,unoriented:configurations.length,exterior:outside,ten_site_spectra:counts}
}
console.log(JSON.stringify(summary(),null,2));
