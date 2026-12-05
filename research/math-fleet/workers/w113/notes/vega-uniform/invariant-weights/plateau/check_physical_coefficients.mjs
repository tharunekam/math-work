import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

function check(guard) {
  const rows=[...guard.match(/def rowMask[\s\S]*?\| _ => 0/)[0].matchAll(/\| \d+ => (\d+)/g)].map(x=>Number(x[1]));
  const ids=Array.from({length:13},(_,i)=>i),edges=ids.flatMap(i=>ids.filter(j=>i<j&&(rows[i]>>j&1)).map(j=>[i,j]));
  if(rows.length!==13||edges.length!==28) throw Error('original graph');
  const base=[0,4,4,0,4,5,5,4,5,5,4,0,0],slope=[4,-4,-4,4,0,0,0,-4,0,0,-4,4,4];
  let policies=0,evaluations=0;
  for(let m=0;m<8192;m++) {
    const cf=ids.map(i=>(m>>i&1)?base[i]:0),sf=ids.map(i=>(m>>i&1)?slope[i]:0);
    const r0=20-cf.reduce((a,b)=>a+b,0),r1=-sf.reduce((a,b)=>a+b,0);
    for(const p of ids) {
      if(m>>p&1) continue;
      const a=[...cf],b=[...sf];a[p]=r0;b[p]=r1;
      let C=-30,L=0,Q=0;
      for(const [i,j] of edges){C+=a[i]*a[j];L+=a[i]*b[j]+a[j]*b[i];Q+=b[i]*b[j];}
      for(const t of [-1,0,1]) {
        const cap=ids.map(i=>base[i]+slope[i]*t);
        const residual=20-ids.reduce((v,i)=>v+((m>>i&1)?cap[i]:0),0);
        if(residual!==r0+r1*t || cap[p]-residual!==base[p]-r0+(slope[p]-r1)*t) throw Error('affine');
        const x=ids.map(i=>i===p?residual:(m>>i&1)?cap[i]:0);
        if(x.reduce((u,v)=>u+v,0)!==20) throw Error('mass');
        const ordered=ids.reduce((sum,i)=>sum+ids.reduce((total,j)=>total+(rows[i]>>j&1)*x[i]*x[j],0),0);
        if(ordered!==2*(30+C+L*t+Q*t*t)) throw Error('original ordered energy');
        evaluations++;
      }
      policies++;
    }
  }
  if(policies!==53248) throw Error('missing mask or pivot');
  return {policies,edges:edges.length,distinct_real_tests_per_policy:3,
    original_ordered_energy_equalities:evaluations,residual_equalities:evaluations,
    slack_equalities:evaluations,mass_equalities:evaluations};
}
const [guard,integer,physical]=process.argv.slice(2).map(p=>readFileSync(p,'utf8'));
const sha=x=>createHash('sha256').update(x).digest('hex');
console.log(JSON.stringify({...check(guard),guard_sha256:sha(guard),integer_source_sha256:sha(integer),physical_source_sha256:sha(physical)},null,2));
