// Exact rational rotations. The exception tests use quadratic equations in the
// rational half-angle parameter; the independent count uses integer coordinates.
const add = (a,b) => [a[0]+b[0],a[1]+b[1]];
const neg = a => [-a[0],-a[1]];
const mul = (a,b) => [a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]];
const conj = a => [a[0],-a[1]];
const norm = a => a[0]*a[0]+a[1]*a[1];
const dist = (a,b) => norm(add(a,neg(b)));
const graph = points => {
  const cnt = new Map();
  for(let i=0;i<points.length;i++) for(let j=0;j<i;j++){
    const d=dist(points[i],points[j]); cnt.set(d,(cnt.get(d)||0)+1);
  }
  return cnt;
};
function law(a,b){
  const z=mul(b,conj(a));
  // Physical squared length = K + C cos(theta) + S sin(theta).
  return [norm(a)+norm(b),-2n*z[0],2n*z[1]];
}
const diff=(x,y)=>x.map((v,i)=>v-y[i]);
const poly=([k,c,s])=>[k+c,2n*s,k-c];
const value=(p,t)=>t===null?p[2]:p[0]+p[1]*t+p[2]*t*t;
function exceptions(A,B){
  const lengths=new Set([0n,...graph(A).keys(),...graph(B).keys(),...A.map(norm),...B.map(norm)]);
  const output=[];
  function keep(l){
    const p=poly(l);
    if(p.every(x=>x===0n))throw Error("degenerate phase equation");
    output.push(p);
  }
  for(let i=0;i<A.length;i++)for(let j=0;j<B.length;j++){
    const l=law(A[i],B[j]);
    for(const d of lengths)keep(diff(l,[d,0n,0n]));
    for(let k=0;k<j;k++)keep(diff(l,law(A[i],B[k])));
    for(let k=0;k<i;k++)keep(diff(l,law(A[k],B[j])));
  }
  return output;
}
function rotated(A,B,t){
  const scale=t===null?1n:1n+t*t;
  const rotor=t===null?[-1n,0n]:[1n-t*t,2n*t];
  const X=A.map(a=>mul(a,[scale,0n])),Y=B.map(b=>mul(b,rotor));
  const color=X.map(a=>Y.map(b=>dist(a,b)));
  const internal=new Set([0n,...graph(X).keys(),...graph(Y).keys(),...X.map(norm),...Y.map(norm)]);
  const bad=color.some(row=>row.some(d=>internal.has(d))||new Set(row).size!==row.length) ||
    Y.some((_,j)=>new Set(color.map(row=>row[j])).size!==X.length);
  if(bad)return false;
  const cross=new Set(color.flat());
  if(cross.size<Math.max(A.length,B.length))throw Error("cross image cardinality");
  for(const points of [X.concat(Y),X.concat(Y,[[0n,0n]])]){
    const counts=graph(points);
    for(const d of cross){
      if(d===0n||!counts.has(d)||counts.get(d)>Math.min(A.length,B.length))
        throw Error("cross matching multiplicity");
    }
    if([...counts.entries()].filter(([d,w])=>d>0n&&w<=points.length).length<Math.max(A.length,B.length))
      throw Error("generic rare bound");
  }
  return true;
}
function run(){
  const star=[[-1,0],[1,0],[0,-1],[0,1],[1,1],[-2,1]].map(a=>a.map(BigInt));
  const configs=Array.from({length:63},(_,index)=>star.filter((_,j)=>((index+1)>>j)&1));
  const phases=[null,...Array.from({length:25},(_,i)=>BigInt(i-12))];
  let templates=0,tests=0,good=0,exceptional=0,eqs=0,goodCentered=0,minSlack=1000;
  for(const A of configs)for(const B of configs){
    const conditions=exceptions(A,B);eqs+=conditions.length;templates++;
    let local=0;
    for(const t of phases){
      const exact=conditions.some(p=>value(p,t)===0n);
      const geometric=rotated(A,B,t);
      if(exact===geometric)throw Error("quadratic and Cartesian classifications disagree");
      tests++;if(geometric){good++;goodCentered++}else{exceptional++;local++}
    }
    if(local>2*conditions.length)throw Error("quadratic root bound");
    minSlack=Math.min(minSlack,2*conditions.length-local);
  }
  return {templates,rotations_per_pair:phases.length,tests,good,exceptional,polynomial_conditions:eqs,
    generic_center_insertions:goodCentered,min_root_budget_slack:minSlack,failures:0};
}
console.log(JSON.stringify(run(),null,2));
