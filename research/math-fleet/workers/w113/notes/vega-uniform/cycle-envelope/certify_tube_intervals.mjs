import {readFileSync} from 'node:fs';

export function certify(paths) {
  const adjacency=[300,312,593,579,1158,3139,4268,2384,4739,3340,4656,4768,3392];
  const target=[[338,-416,328],[0,260,40],[338,-286,248],[338,-676,588],[0,390,-140]];
  const slots=['0','13/38','13/28','13/18','1'];
  const bit=(m,i)=>(m>>i)&1;
  const coords=Array.from({length:13},(_,i)=>i);
  const parse=s=>{const [p,q='1']=s.split('/');return [+p,+q]};
  function at(s,m,pivot,support){
    const [p,q]=parse(s),capacity=coords.map(i=>bit(support,i)?26*q-16*p:10*p);
    if(bit(m,pivot)||capacity.some(v=>v<0))throw Error('bad capacity or pivot');
    const half=coords.map(i=>bit(m,i)?capacity[i]:0);
    half[pivot]=65*q-half.reduce((a,b)=>a+b,0);
    if(capacity.reduce((a,b)=>a+b,0)!==130*q||half.reduce((a,b)=>a+b,0)!==65*q||
       half.some((v,i)=>v<0||v>capacity[i]))throw Error('infeasible endpoint');
    return {p,q,capacity,half};
  }
  function form(x,y){let e=0;for(const i of coords)for(const j of coords)if(bit(adjacency[i],j))e+=x.half[i]*y.half[j];return e}
  function want(x,y,co){const [a,b,c]=co;return 2*a*x.q*y.q+b*(x.p*y.q+y.p*x.q)+2*c*x.p*y.p}
  const result=[];
  let count=0,values=0;
  for(const ray of paths){
    let previous='0',segments=[];
    for(const [l,r,co,mask,pivot] of ray.attaining){
      const lower=slots.indexOf(l),upper=slots.indexOf(r),piece=target.findIndex(t=>t.every((a,i)=>a===co[i]));
      if(l!==previous||lower<0||upper<=lower||piece<0)throw Error('interval coverage');
      const a=at(l,mask,pivot,ray.support),b=at(r,mask,pivot,ray.support);
      const k=[form(a,a),form(a,b),form(b,a),form(b,b)];
      if(k[0]!==want(a,a,co)||k[1]!==want(a,b,co)||k[2]!==k[1]||k[3]!==want(b,b,co))throw Error('Bernstein mismatch');
      segments.push({lower,upper,piece,full_mask:mask,pivot,left_capacity:a.capacity,left_half:a.half,
        right_capacity:b.capacity,right_half:b.half,ordered_forms:k});
      previous=r;count++;values+=4;
    }
    if(previous!=='1')throw Error('incomplete unit interval');
    result.push({mask:ray.support,segments});
  }
  if(paths.length!==66||count!==194||values!==776)throw Error('unexpected family');
  return {denominator_unit:130,half_unit:65,slots,target,original_adjacency_masks:adjacency,
    support_count:66,segment_count:count,exact_ordered_bilinear_products:values,rays:result};
}

const input=JSON.parse(readFileSync(new URL('./all-cycles.json',import.meta.url),'utf8'));
process.stdout.write(JSON.stringify(certify(input),null,2)+'\n');
