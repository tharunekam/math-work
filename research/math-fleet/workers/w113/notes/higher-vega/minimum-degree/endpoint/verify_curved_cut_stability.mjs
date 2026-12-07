function replay() {
  function gcd(a,b) {return b ? gcd(b,a%b) : (a<0n ? -a : a);}
  function q(a,b=1n) {a=BigInt(a);b=BigInt(b);if(!b)throw Error('zero denominator');const g=gcd(a,b)*(b<0n?-1n:1n);return [a/g,b/g];}
  const add=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
  const mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]), div=(a,b)=>q(a[0]*b[1],a[1]*b[0]);
  const neg=a=>q(-a[0],a[1]), sub=(a,b)=>add(a,neg(b)),sq=a=>mul(a,a);
  const sum=(...a)=>a.reduce(add,q(0)),prod=(...a)=>a.reduce(mul,q(1));
  const cmp=(a,b)=>a[0]*b[1]<b[0]*a[1]?-1:a[0]*b[1]>b[0]*a[1]?1:0;
  const min=(a,b)=>cmp(a,b)<0?a:b,max=(a,b)=>cmp(a,b)>0?a:b;
  const positive=a=>max(a,q(0)),abs=a=>max(a,neg(a)),out=a=>a.join('/');

  const zero=q(0),one=q(1),m=5;
  const rows=[];
  for(let i=0;i<5;i++)for(const d of [1,-1]){
    const row=Array(10).fill(0);
    row[i]-=2;row[(i+d+5)%5]-=4;
    row[5+i]+=2;row[5+(i+d+5)%5]+=2;row[5+(i+2*d+10)%5]+=1;
    rows.push(row);}
  const sums=[Array.from({length:10},(_,k)=>+(k<5)),Array.from({length:10},(_,k)=>+(k>=5))];
  function inverse(A){const a=A.map((v,i)=>[...v.map(x=>q(x)),...Array.from({length:10},(_,j)=>q(+(i===j)))]);let det=one;
    for(let j=0;j<10;j++){let p=j;while(p<10&&!a[p][j][0])p++;if(p===10)return null;
      if(p!==j){[a[p],a[j]]=[a[j],a[p]];det=neg(det);}
      const pivot=a[j][j];det=mul(det,pivot);a[j]=a[j].map(v=>div(v,pivot));
      for(let i=0;i<10;i++)if(i!==j){const v=a[i][j];a[i]=a[i].map((x,k)=>sub(x,mul(v,a[j][k])));}}
    const inv=a.map(v=>v.slice(10));
    for(let i=0;i<10;i++)for(let j=0;j<10;j++)
      if(cmp(sum(...inv[i].map((x,k)=>mul(x,q(A[k][j])))),q(+(i===j))))throw Error('inverse left identity');
    return {det,inv};}
  let best=null,full=0;
  for(let a=0;a<10;a++)for(let b=a+1;b<10;b++){
    const keep=rows.map((_,i)=>i).filter(i=>i!==a&&i!==b);
    const A=[...keep.map(i=>rows[i]),...sums],chosen=inverse(A);if(!chosen)continue;full++;
    const bound=chosen.inv.map(v=>sum(...v.slice(0,8).map(abs))).reduce(max);
    if(best===null||cmp(bound,best.bound)<0)best={bound,keep,A,chosen};}
  let det=Array(5).fill(0);
  for(const [i,v] of [[0,-1],[1,-2]])for(const [j,w] of [[0,2],[-1,2],[-2,1]]){
    det[(i+j+5)%5]+=v*w;det[(-i-j+5)%5]-=v*w;}
  if(det.join(',')!=='0,0,1,-1,0')throw Error('cyclic symbol');
  function verifyPhysical(tau){
    const k=neg(add(q(3,5),tau)),pc=q(2,5),t1=div(sq(pc),q(5)),t2=add(prod(q(2,5),pc,sub(k,pc)),div(sq(pc),q(2)));
    if(cmp(mul(q(125,4),t1),one)||cmp(neg(mul(q(125,4),t2)),add(q(5,2),mul(q(5),tau))))throw Error('measured triangle inverse');
    return [out(tau),out(t2),out(neg(mul(q(125,4),t2)))];}
  return {circulant_symbol_for_A_and_twice_B:det,physical_row_order:'i=0..4; d=+1 then -1',nonsingular_eight_selector_subsets:full,
    retained_rows:best.keep,augmented_matrix:best.A,determinant:out(best.chosen.det),
    inverse_row_sum_bound_on_eight_nonzero_rhs:out(best.bound),literal_inverse:best.chosen.inv.map(a=>a.map(out)),triangle_inverse:[q(1,1000),q(1,100),q(1,50),q(3,100),q(1,25)].map(verifyPhysical)};
}
console.log(JSON.stringify(replay(),null,2));
