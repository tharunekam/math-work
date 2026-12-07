// Exact polynomial identity checks for the generic upper examples.
// All coefficients and exponents here are integers below 2^53.
// Variable number 0 denotes the monomial 1.
function affine(constant, variable=0) {
  return variable ? [[variable,1]] : constant ? [[0,constant]] : [];
}
function squaredDistance(p,q) {
  const terms=new Map();
  for(let j=0;j<2;j++){
    const row=new Map(p[j]);
    for(const [v,c] of q[j]) row.set(v,(row.get(v)||0)-c);
    for(const [a,x] of row) for(const [b,y] of row){
      const pair=Math.min(a,b)+','+Math.max(a,b);
      terms.set(pair,(terms.get(pair)||0)+x*y);
    }
  }
  return [...terms].filter(([,c])=>c!==0).sort(([x],[y])=>x.localeCompare(y))
    .map(([m,c])=>m+'='+c).join(';');
}
function minimum(d) {
  const r=Math.floor(d/2);
  return (r+2)*(r+1)/2+(d%2)*(r+1);
}
function verify() {
  const origins=[[affine(0),affine(0)],[affine(2),affine(0)]];
  const used=new Set([squaredDistance(...origins)]);
  let nextVariable=1,checks=0,pairs=0;
  for(let r=0;r<=180;r++){
    if(used.size!==minimum(2*r)) throw Error('even '+r);
    const odd=[affine(1),affine(0,nextVariable)];
    const local=new Set(origins.map(p=>squaredDistance(p,odd)));
    for(const key of local) if(used.has(key)) throw Error('unintended old spoke '+r);
    if(local.size+used.size!==minimum(2*r+1)) throw Error('odd '+r);
    if(squaredDistance(origins[0],odd)!==squaredDistance(origins[1],odd)) throw Error('midline '+r);
    pairs+=origins.length;
    const x=[affine(0,nextVariable++),affine(0,nextVariable++)];
    for(const p of origins) used.add(squaredDistance(p,x));
    pairs+=origins.length;origins.push(x);
    checks+=2;
  }
  let budgets=0;
  for(let a=0;a<=1200;a++) for(let b=0;b<=1200;b++){
    const t=a+b+2, exact=t*(t-1)/2-b;
    if(exact<minimum(2*a+b)) throw Error('invalid budget '+a+','+b);
    if((exact===minimum(2*a+b)) !== (b<=1)) throw Error('unexpected equality '+a+','+b);
    budgets++;
  }
  return {independent_polynomial_charts:checks,largest_rank:361,
    symbolic_spokes_compared:pairs,retained_site_budgets:budgets,
    arithmetic:'exact integral coefficients and products below 2^53',failures:0};
}

console.log(JSON.stringify(verify(), null, 2));
