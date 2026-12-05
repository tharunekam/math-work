const fs = require('fs');
const path = require('path');
const kernel = fs.readFileSync(path.join(__dirname,'../published-dn.cjs'),'utf8').split("const fs = require('fs');")[0];
const {Q,q,j,cmp,V,sq,add,sub,mul,div,exact,neg,pointadd,cliqueNormalization}=new Function(kernel+'return {Q,q,j,cmp,V,sq,add,sub,mul,div,exact,neg,pointadd,cliqueNormalization};')();
function rationalRoot(t) {
  const a=exact(t[0]), b=exact(t[1]);
  return a===null||b===null?null:q(a,b);
}
function halves(F,rs,x){
  const lead=Q(F[3]),y=rationalRoot(V(F,x)),X=mul(lead,x),Y=mul(lead,y);
  const R=rs.map(r=>rationalRoot(mul(lead,sub(x,r))));
  if(R.some(v=>v===null))return [];
  const distinct=new Map();
  for(let i of [1,-1])for(let j of [1,-1])for(let k of [1,-1]){
    const [a,b,c]=[mul(Q(i),R[0]),mul(Q(j),R[1]),mul(Q(k),R[2])];
    if(cmp(mul(mul(a,b),c),neg(Y)))continue;
    const pair=add(add(mul(a,b),mul(b,c)),mul(c,a));
    const H=[div(add(X,pair),lead),div(sub(neg(Y),mul(add(add(a,b),c),pair)),lead)];
    if(cmp(sq(H[1]),V(F,H[0])))throw Error('off-curve half');
    const Z=pointadd(F,H,H);
    if(!Z||cmp(Z[0],x)||cmp(sq(Z[1]),sq(y)))throw Error('bad doubling');
    if(H[1][0])distinct.set(H[0].join('/'),H[0]);
  }
  return [...distinct.values()];
}
function run(row,radius,need,maxDepth=0){
  const F=row.F.map(BigInt),rs=row.roots.map(r=>q(...r.split('/').map(BigInt)));
  const gens=row.xs.map((v,i)=>[Q(v),Q(row.ys[i])]), tor=rs.map(r=>[r,Q(0)]);
  if(gens.some(p=>cmp(sq(p[1]),V(F,p[0])))||rs.some(r=>V(F,r)[0]))throw Error('source point or branch');
  const multiples=gens.map(P=>{let a=[null];for(let k=1;k<=radius;k++)a.push(pointadd(F,a[k-1],P));return a});
  const coords=new Map();let words=0;
  function save(P){if(!P)return;for(let T of [null,...tor]){let R=pointadd(F,P,T);if(R&&R[1][0])coords.set(j(R[0]),R[0]);}}
  function dfs(at,budget,P,started){
    if(at===gens.length){if(started){words++;save(P)}return;}
    dfs(at+1,budget,P,started);
    for(let k=1;k<=budget;k++){
      let M=multiples[at][k];dfs(at+1,budget-k,pointadd(F,P,M),true);
      if(started)dfs(at+1,budget-k,pointadd(F,P,M?[M[0],neg(M[1])]:null),true);
    }
  }
  dfs(0,radius,null,false);
  for(let P of gens)if(!coords.has(j(P[0])))throw Error('missing generator');
  const initial=coords.size,growth=[],seen=new Set();
  let batch=[...coords.values(),...rs];
  for(let d=1;d<=maxDepth&&batch.length;d++){
    let fresh=[],divisible=0;
    for(let x of batch){
      const id=j(x);if(seen.has(id))continue;seen.add(id);
      const hs=halves(F,rs,x);if(hs.length)divisible++;
      for(let h of hs){let k=j(h);if(!coords.has(k)){coords.set(k,h);fresh.push(h)}}
    }
    growth.push({tested:batch.length,divisible,added:fresh.length});
    batch=fresh;
  }
  const R=cliqueNormalization(rs,[...coords.values()],need);
  return{xs:row.xs,rho:row.rho,radius,words,initial,growth,...R.stats,hits:R.ys};
}
const rows=JSON.parse(fs.readFileSync(path.join(__dirname,'curves.json'),'utf8'));
for(const r of rows)console.log(j(run(r,Number(process.argv[2]||3),Number(process.argv[3]||6),Number(process.argv[4]||0))));
