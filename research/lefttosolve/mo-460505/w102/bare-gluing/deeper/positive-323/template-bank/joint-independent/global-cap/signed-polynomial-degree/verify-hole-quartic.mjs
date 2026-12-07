// Run against the pinned direct signed-27 enumeration. Pass the full path to
// enumerate-vector-host-signs.mjs as argv[2]; the README records its immutable blob.
import {pathToFileURL} from "node:url";
import {resolve} from "node:path";
const {coordinates,enumeratePG2Templates}=await import(pathToFileURL(resolve(process.argv[2])).href);
const A=coordinates(), family=enumeratePG2Templates(A);
const {plus,neg,rep}=A;
const trits=(n,k)=>Array.from({length:k},(_,i)=>Math.floor(n/3**i)%3);
const check=(b,m)=>{if(!b)throw Error(m)};
const scale=(n,t)=>n===0?0:n===1?t:neg[t];
let pointChecks=0,localMoments=0,localForms=0;
for(const table of family.templates){
  const D=new Map([...table,[0,0]]);
  const totals=[...new Set(table.map(([,t])=>t).filter(Boolean))].sort((a,b)=>a-b);
  check(totals.length===3,"three signed long values");
  const t0=totals[0],t1=D.get(rep[t0]),t2=D.get(rep[t1]),T=[t0,t1,t2];
  check(new Set(T).size===3 && D.get(rep[t2])===t0,"signed cycle");
  const seen=new Set();
  for(let u=0;u<27;u++){
    const c=trits(u,3);let x=0,y=0;
    for(let i=0;i<3;i++){
      x=plus(x,scale(c[i],T[i]));
      const r=(c[(i+2)%3]**2*(1-c[(i+1)%3]**2)%3+3)%3;
      y=plus(y,scale(r,T[i]));
    }
    check(!seen.has(x) && D.get(rep[x])===y,"local quartic formula");
    seen.add(x);pointChecks++;
  }
  for(let i=0;i<3;i++)for(let j=i;j<3;j++)for(let k=0;k<3;k++){
    let physical=0,holes=0;
    for(let u=0;u<27;u++){
      let q=trits(u,3),v=trits(D.get(rep[u]),3);
      physical+=q[i]*q[j]*v[k];
    }
    for(const t of T){let d=trits(t,3);holes+=d[i]*d[j]*d[k];}
    check((physical-holes)%3===0,"signed hole moments");localMoments++;
  }
  localForms++;
}
check(localForms===3744 && pointChecks===101088 && localMoments===67392,"full classified domain");
console.log(JSON.stringify({signed_models:localForms,coordinate_checks:pointChecks,signed_quadratic_moment_checks:localMoments,
  local_polynomial:"sum_i t_i*x_(i-1)^2*(1-x_(i+1)^2)",global_top_tensor:"sum_t t tensor t tensor t"}));
