import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';

function checkPlateauLower(rows) {
  const n=13, vertices=Array.from({length:n},(_,i)=>i);
  const orbit=[0,1,1,0,2,3,3,1,3,3,1,0,0];
  const constant=orbit.map(k=>[0,4,4,5][k]), slope=orbit.map(k=>[4,-4,0,0][k]);
  const edges=vertices.flatMap(i=>vertices.filter(j=>j>i&&((rows[i]>>j)&1)).map(j=>[i,j]));
  const x=[0,15,20,24],scale=240,summary={policies:0,intersecting:0,rationally_nonnegative:0,exceptional:0,intervals:{separated:0,bernstein:0,exceptional:0},points:{infeasible:0,ordinary:0,exceptional:0},domains:{},constant_optimizers:[],exceptional_optimizers:[],per_pivot:[]};
  const delta=(v,l,h)=>v[0]*2*scale*scale+v[1]*scale*(l+h)+2*v[2]*l*h;
  const affine=(c,s,t)=>scale*c+s*t;
  function negativeInside(l,h){return l<=0&&h<=0&&(l<0||h<0);}
  for(const p of vertices) {
    const tally={pivot:p,policies:0,intersecting:0,ordinary:0,exceptional:0};
    for(let m=0;m<(1<<n);m++) {
      if((m>>p)&1) continue;
      summary.policies++;tally.policies++;
      const c=constant.map((v,i)=>(m>>i)&1?v:0),s=slope.map((v,i)=>(m>>i)&1?v:0);
      c[p]=20-c.reduce((a,b)=>a+b,0);s[p]=-s.reduce((a,b)=>a+b,0);
      const f=[-30,0,0];
      for(const [i,j] of edges){f[0]+=c[i]*c[j];f[1]+=c[i]*s[j]+c[j]*s[i];f[2]+=s[i]*s[j];}
      const exceptional=f[0]===4&&f[1]===-40&&f[2]===-16;
      const residual=x.map(t=>affine(c[p],s[p],t));
      const slack=x.map(t=>affine(constant[p]-c[p],slope[p]-s[p],t));
      const feasible=residual.map((z,i)=>z>=0&&slack[i]>=0);
      const active=[];
      for(let j=0;j<x.length;j++){
        if(!feasible[j]){summary.points.infeasible++;continue;}
        active.push(j);
        if(delta(f,x[j],x[j])>=0)summary.points.ordinary++;
        else if(exceptional)summary.points.exceptional++;
        else throw Error('Missing endpoint bound '+[m,p,j,f]);
      }
      for(let j=0;j+1<x.length;j++){
        if(negativeInside(residual[j],residual[j+1])||negativeInside(slack[j],slack[j+1])){summary.intervals.separated++;continue;}
        if(!feasible[j]||!feasible[j+1])throw Error('Unpartitioned feasibility boundary '+[p,m,j]);
        const l=x[j],h=x[j+1];
        if(delta(f,l,l)>=0&&delta(f,l,h)>=0&&delta(f,h,h)>=0)summary.intervals.bernstein++;
        else if(exceptional)summary.intervals.exceptional++;
        else throw Error('Missing Bernstein bound '+[m,p,j,f]);
      }
      if(!active.length)continue;
      summary.intersecting++;tally.intersecting++;
      const first=x[active[0]],last=x[active[active.length-1]],domain=first+','+last;
      summary.domains[domain]=(summary.domains[domain]||0)+1;
      if(exceptional){
        if(first!==0||last!==24)throw Error('Incomplete exceptional interval');
        summary.exceptional++;tally.exceptional++;
        summary.exceptional_optimizers.push([p,m]);
      }else{
        if([delta(f,first,first),delta(f,first,last),delta(f,last,last)].some(a=>a<0))throw Error('Whole feasible interval');
        summary.rationally_nonnegative++;tally.ordinary++;
        if(f.every(v=>v===0))summary.constant_optimizers.push([p,m]);
      }
    }
    summary.per_pivot.push(tally);
  }
  if(edges.length!==28||summary.policies!==53248||summary.intersecting!==10816||summary.exceptional!==16||summary.rationally_nonnegative!==10800||summary.constant_optimizers.length!==12)throw Error('Incomplete physical census');
  return summary;
}

const read = name => readFileSync(new URL(name,import.meta.url),'utf8');
const guard = read('../../../c00-sharpness/C00PrimitiveGuard.lean');
if (createHash('sha256').update(guard).digest('hex') !== '680f3e5fcf2698f80a6c54912f2a59456f084c0c6ee78410326302b82b34324b') throw Error('Original adjacency table');
const rows = [...guard.match(/def rowMask[\s\S]*?\| _ => 0/)[0].matchAll(/\| \d+ => (\d+)/g)].map(m => Number(m[1]));
const checked = checkPlateauLower(rows);
if (JSON.stringify(checked) !== JSON.stringify(JSON.parse(read('rational-census.json')))) throw Error('Original policy census');
console.log(JSON.stringify(checked,null,2));
