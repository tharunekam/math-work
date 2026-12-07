"use strict";
function auditRadices(){
  const row=[0,4,7,27,32,93,137,212,355,500,667,1121,1810,3154,3692,4562,6087,8011,8822,10131,12766,14400,16604,18011,21530];
  function assert(x,msg){if(!x)throw new Error(msg)}
  function mod(x,p){return ((x%p)+p)%p}
  function rank(a,p){
    const a1=a.map(v=>v.slice()); let r=0;
    for(let j=0;j<a1[0].length;j++){
      let t=r;while(t<a1.length && !a1[t][j])t++;if(t===a1.length)continue;
      [a1[t],a1[r]]=[a1[r],a1[t]];
      for(let k=r+1;k<a1.length;k++){
        const f=a1[k][j],h=a1[r][j];
        for(let s=j;s<a1[k].length;s++)a1[k][s]=mod(h*a1[k][s]-f*a1[r][s],p);
      }r++;if(r===a1.length)break;
    }return r
  }
  function digits(x,b){return [x%b,Math.floor(x/b)%b,Math.floor(x/(b*b))]}
  function verifyChart(X,p){
    const sums=new Set();
    for(let i=0;i<X.length;i++)for(let j=i;j<X.length;j++)for(let k=j;k<X.length;k++){
      const key=X[i].map((a,h)=>(a+X[j][h]+X[k][h])%p).join(",");
      assert(!sums.has(key),"collision");sums.add(key)
    }return sums.size
  }
  const p=211,bs=[];
  for(let b=Math.ceil(p/8);b<=p/6;b++)bs.push(b);
  const sites=row.filter(x=>x<bs[0]**3),charts=bs.map(b=>sites.map(x=>digits(x,b)));
  const count=charts.map(X=>verifyChart(X,p));
  const eq=[],mid=[];
  for(let i=0;i<bs.length;i++)for(let j=i+1;j<bs.length;j++){
    const mat=charts[i].map(d=>[...d,1]),r=rank(mat,p);
    const extra=charts[j][0].map((_,l)=>rank(mat.map((z,h)=>[...z,charts[j][h][l]]),p));
    if(extra.every(k=>k===r))eq.push([bs[i],bs[j]]);
    if(extra[1]===r)mid.push([bs[i],bs[j]]);
  }
  const p2=65537,core=row.filter(x=>10800<=x&&x<21600);
  const matrix=core.map(x=>core.map(b=>digits(x,b)[1]));
  assert(matrix.every((line,i)=>line.every((y,j)=>y===Number(i>=j))),"staircase");
  assert(rank(matrix,p2)===core.length,"rank");
  for(const b of core)verifyChart(row.map(x=>digits(x,b)),p2);
  return {row,first_prime:p,first_radices:bs,common_input_sites:sites.length,
    unordered_triples_per_chart:count[0],labelled_affine_pairs:eq,pairs_with_exact_affine_middle_coordinate:mid,
    second_prime:p2,radices_at_sites:core,triangular_matrix:matrix,middle_column_rank:rank(matrix,p2)}
}
if(typeof module!=="undefined"&&require.main===module)console.log(JSON.stringify(auditRadices(),null,2));
