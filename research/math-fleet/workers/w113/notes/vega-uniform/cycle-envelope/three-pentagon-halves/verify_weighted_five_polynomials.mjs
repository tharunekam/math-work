import {readFileSync} from "node:fs";
function check(records) {
  const idx=[0,1,2,3,4], tested=new Set;
  const basis=idx.map(i=>idx.map(k=>Number(i===k)));
  const add=(u,v)=>u.map((z,i)=>z+v[i]);
  const probes=[...basis,...idx.flatMap(i=>idx.slice(i+1).map(j=>add(basis[i],basis[j])))];
  let product=0, impossible=0, monomials=0;
  for(const t of records) {
    const {p,m}=t, key=p+":"+m;
    if(!idx.includes(p)||!Number.isInteger(m)||m<0||m>=32||(m>>p&1)||tested.has(key))
      throw Error('Invalid endpoint index '+key);
    tested.add(key);
    const F=idx.filter(j=>(m>>j)&1);
    if(JSON.stringify(F)!==JSON.stringify(t.full))throw Error('Full set mismatch '+key);
    for(const d of probes) {
      const a=idx.map(i=>d[(i+1)%5]+d[(i+2)%5]);
      const half=d.reduce((s,v)=>s+v,0);
      const r=half-F.reduce((s,j)=>s+a[j],0);
      const residualDot=t.r.reduce((s,k,j)=>s+k*d[j],0);
      if(residualDot!==r)throw Error('Residual mismatch '+key);
      if(t.kind==='infeasible') {
        if(!['residual','slack'].includes(t.negative)||t.coeffs.length!==5||
           !t.coeffs.every(k=>Number.isInteger(k)&&k<=0)||!t.coeffs.some(k=>k<0))throw Error('Wrong sign '+key);
        const val=t.negative==='residual'?r:a[p]-r;
        if(val!==t.coeffs.reduce((s,k,j)=>s+k*d[j],0))throw Error('Linear identity '+key);
        continue;
      }
      if(t.kind!=='product'||!idx.includes(t.i)||![t.i,(t.i+2)%5].includes(t.j))
        throw Error('Wrong candidate '+key);
      const x=a.map((v,j)=>j===p?r:F.includes(j)?v:0);
      const E=x.reduce((s,v,j)=>s+v*x[(j+1)%5],0);
      if(t.terms.some(([i,j,k])=>!idx.includes(i)||!idx.includes(j)||i>j||!Number.isInteger(k)||k<=0))
        throw Error('Wrong monomial '+key);
      const remainder=t.terms.reduce((s,[i,j,k])=>s+k*d[i]*d[j],0);
      if(E-d[t.i]*a[t.j]!==remainder)throw Error('Quadratic identity '+key);
    }
    if(t.kind==='product'){product++;monomials+=t.terms.length}else impossible++;
  }
  if(tested.size!==80||monomials!==140||product!==50||impossible!==30)throw Error('Wrong census');
  return {endpoints:tested.size,product,impossible,monomials,quadraticProbes:probes.length};
}
console.log(JSON.stringify(check(JSON.parse(readFileSync(process.argv[2],"utf8")))));
