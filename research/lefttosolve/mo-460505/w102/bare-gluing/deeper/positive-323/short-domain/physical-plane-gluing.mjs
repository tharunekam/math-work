import {readFileSync, writeFileSync, existsSync} from 'node:fs';
import {makeVectorAlgebra, defectsOfSample} from './stabilized-hulls.mjs';

const [corpusFile,directionFile,outDir] = process.argv.slice(2);
const corpus=JSON.parse(readFileSync(corpusFile)), tasks=JSON.parse(readFileSync(directionFile));
const A=makeVectorAlgebra(), {V,plus,sub,neg,rep}=A;
const add=(x,y)=>plus[x*V+y], minus=(x,y)=>sub[x*V+y];
const input=defectsOfSample(corpus.sample_record);
const baseNonshort=new Set([...corpus.excluded_short_directions,1446,320]);
function test(d,suspect){
  const D = new Int16Array(V).fill(-1), nonshort=new Uint8Array(V);
  for(const [u,t]of input){D[u]=t;if(t)nonshort[rep[u]]=1;}
  for(const u of baseNonshort)nonshort[u]=1;
  if(d!==null){if(D[d]>=0||nonshort[d])throw Error('Not an open unary assumption');D[d]=D[neg[d]]=0;}
  const present=[...D].flatMap((t,u)=>t>=0?[u]:[]);
  const nonlinear=(x,y,z)=>{
    const total=add(x,add(y,z));
    for(const v of [minus(x,y),minus(x,z),minus(y,z)]){
      if((D[v]>=0&&D[v]!==total)||(total===0&&nonshort[rep[v]]))return true;
    }
    return false;
  };
  function normal(a,b,c){
    let best=V*V,at=0;
    for(const [x,y,z]of [[a,b,c],[b,c,a],[c,a,b]]){
      const p=minus(y,x),q=minus(z,x),n=Math.min(p,q)*V+Math.max(p,q);
      if(n<best){best=n;at=x;}
    }
    return [best,at];
  }
  function direct(seed){
    const points=[...new Set(seed)], inside=new Set(points);
    for(let i=1;i<points.length;i++)for(let j=0;j<i;j++){
      const x=points[i],y=points[j],t=D[minus(x,y)];
      if(t<0)continue;
      const z=minus(t,add(x,y));
      if(!inside.has(z)){inside.add(z);points.push(z);if(points.length===28)return points;}
    }
    return points;
  }
  const fragments=[],signatures=new Set(),roots=new Set();
  for(let i=1;i<present.length;i++)for(let j=0;j<i;j++){
    const a=present[i],b=present[j];if(!nonlinear(0,a,b))continue;
    const [key]=normal(0,a,b);if(roots.has(key))continue;roots.add(key);
    const seed=[0,Math.floor(key/V),key%V],points=direct(seed);
    if(points.length<4)continue;
    let signature;
    for(const at of points){const s=points.map(x=>minus(x,at)).sort((a,b)=>a-b).join(',');if(signature===undefined||s<signature)signature=s;}
    if(signatures.has(signature))continue;signatures.add(signature);fragments.push({seed,points});
  }
  fragments.sort((x,y)=>y.points.length-x.points.length);
  const index=new Map();
  for(let f=0;f<fragments.length;f++){
    const X=fragments[f].points;
    for(let i=2;i<X.length;i++)for(let j=1;j<i;j++)for(let k=0;k<j;k++){
      const a=X[i],b=X[j],c=X[k],[key,at]=normal(a,b,c);
      const shifts=add(a,add(b,c))===0?[a,b,c]:[at];
      if(!index.has(key))index.set(key,[]);
      for(const o of shifts)index.get(key).push(f*V+o);
    }
  }
  function grow(seed){
    if(!nonlinear(...seed))return null;
    const points=seed.slice(),inside=new Set(points),periods=new Set(),glued=new Set(),steps=[];
    let links=0;
    function insert(x){if(inside.has(x))return false;inside.add(x);points.push(x);return true;}
    function certify(){
      return {seed,steps,endpoint:points.slice(0,28),size:28,geometric_gluings:links,
        input_nonshort_dependencies:[...new Set(steps.flatMap(s=>{
          if(s.type==='period')return[s.direction];
          return s.type==='glue'&&s.shared.length===3&&add(s.shared[0],add(s.shared[1],s.shared[2]))===0?[rep[minus(s.shared[0],s.shared[1])]]:[];
        }))].sort((a,b)=>a-b)};
    }
    for(let i=0;i<points.length;i++){
      const x=points[i];
      for(let j=0;j<i;j++){
        const y=points[j],delta=minus(x,y),r=rep[delta],t=D[delta],sum=add(x,y);
        if(t>=0){
          const z=minus(t,sum);
          if(insert(z)){steps.push({type:'join',pair:[x,y],point:z});if(points.length>=28)return certify();}
        }
        const third=neg[sum];
        if(nonshort[r]&&inside.has(third)&&!periods.has(r)){
          periods.add(r);steps.push({type:'period',triple:[x,y,third],direction:r});
          for(let n=0;n<points.length;n++){
            const p=points[n];
            for(const shift of [r,neg[r]]){const z=add(p,shift);if(insert(z)){steps.push({type:'translate',old:p,shift,point:z});if(points.length>=28)return certify();}}
          }
        }
      }
      for(const r of periods)for(const shift of [r,neg[r]]){
        const z=add(x,shift);if(insert(z)){steps.push({type:'translate',old:x,shift,point:z});if(points.length>=28)return certify();}
      }
      for(let j=1;j<i;j++)for(let k=0;k<j;k++){
        const y=points[j],z=points[k],signature=normal(x,y,z),bucket=index.get(signature[0]);
        if(!bucket)continue;
        const rigid=nonlinear(x,y,z),anchors=add(x,add(y,z))===0?[x,y,z]:[signature[1]];
        for(const anchor of anchors)for(const entry of bucket){
          const f=Math.floor(entry/V),shift=minus(anchor,entry%V),id=f*V+shift;
          if(glued.has(id))continue;
          const fragment=fragments[f],copy=fragment.points.map(p=>add(p,shift));
          const shared=copy.filter(p=>inside.has(p));
          if(shared.length===copy.length){glued.add(id);continue;}
          if(!copy.includes(x)||!copy.includes(y)||!copy.includes(z))continue;
          if(!rigid&&shared.length<4)continue;
          const sharedProof=rigid?[x,y,z]:shared.slice(0,4);
          steps.push({type:'glue',fragment_seed:fragment.seed.map(p=>add(p,shift)),shared:sharedProof});
          glued.add(id);links++;
          for(const p of copy){insert(p);if(points.length>=28)return certify();}
        }
      }
    }
    return null;
  }
  const seeds=[];
  if(suspect){const k=suspect[5];seeds.push([suspect[2],suspect[3],suspect[4]],[0,Math.floor(k/V),k%V]);}
  seeds.push(...fragments.map(f=>f.seed));
  for(let j=0;j<seeds.length;j++){
    const result=grow(seeds[j]);if(result)return {sample:323,assumed_short:d,plane_limit:27,bare_assignments:input.length,
      initial_fragment_count:fragments.length,trials:j+1,physical_contradiction:result,ambient_completion_proved:false};
  }
  return {sample:323,assumed_short:d,plane_limit:27,bare_assignments:input.length,initial_fragment_count:fragments.length,
    trials:seeds.length,physical_contradiction:null,ambient_completion_proved:false};
}
for(const {direction,witness} of tasks){
  const path=outDir+'/'+(direction===null?'bare':direction)+'.json';if(existsSync(path))continue;
  const r=test(direction,witness);writeFileSync(path,JSON.stringify(r)+'\n');
  console.log('expanded',direction,r.trials,'of',r.initial_fragment_count,Boolean(r.physical_contradiction));
}
