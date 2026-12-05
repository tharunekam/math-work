import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
import { dirname, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

const vertices = Array.from({length:13},(_,i)=>i);
const all = (1<<13)-1;
const assert = (ok, message) => { if (!ok) throw new Error(message); };
const bit = i => 1<<i;
const elements = mask => vertices.filter(i => (mask & bit(i)) !== 0);
const key = x => x.join(',');
const faceKey = (full,free) => full + '|' + free;
const cost = (x,edges) => edges.reduce((e,[i,j]) => e+x[i]*x[j],0);

function endpointAudit(weights,edges) {
  const total = weights.reduce((s,x)=>s+x,0);
  let minimum = Infinity, feasible = 0, minimizers = [];
  for (let p=0; p<13; p++) {
    for (let full=0; full<=all; full++) {
      if (full & bit(p)) continue;
      const x = vertices.map(i => full & bit(i) ? 2*weights[i] : 0);
      const pivot = total - x.reduce((s,v)=>s+v,0);
      if (!(0 < pivot && pivot < 2*weights[p])) continue;
      feasible++;
      x[p] = pivot;
      const score = cost(x,edges);
      if (score < minimum) { minimum = score; minimizers = []; }
      if (score === minimum) minimizers.push({full,free:bit(p),doubled:x});
    }
  }
  const segments = new Set(), degree = new Map(minimizers.map(v=>[key(v.doubled),0]));
  for (let i=0; i<minimizers.length; i++) {
    for (let j=0; j<i; j++) {
      const left = minimizers[i].doubled, right = minimizers[j].doubled;
      const middle = left.map((x,k)=>x+right[k]);
      const value = cost(middle,edges);
      assert(value>=4*minimum,'a verified midpoint improves the endpoint minimum');
      if (value!==4*minimum) continue;
      let full=0,free=0;
      for (const k of vertices) {
        if (middle[k]===4*weights[k]) full |= bit(k);
        else if (middle[k]>0) free |= bit(k);
      }
      assert(elements(free).length===2,'unexpected optimal midpoint with three free coordinates');
      assert(!edges.some(([a,b])=>(free & bit(a)) && (free & bit(b))),'adjacent free coordinates');
      const tag=faceKey(full,free);
      assert(!segments.has(tag),'duplicate optimal segment');
      segments.add(tag);
      degree.set(key(left),degree.get(key(left))+1);
      degree.set(key(right),degree.get(key(right))+1);
    }
  }
  assert([...degree.values()].every(n=>n<=1),'two minimizing segments meet');
  return {feasible,minimum,minimizers,segments,degree};
}

function classify(weights,masks,edges) {
  const endpoint=endpointAudit(weights,edges);
  const total=weights.reduce((s,x)=>s+x,0);
  const mass=Array(all+1).fill(0), internal=Array(all+1).fill(0);
  const independent=Array(all+1).fill(false);
  independent[0]=true;
  for (let mask=1;mask<=all;mask++) {
    const rest=mask & (mask-1), i=31-Math.clz32(mask ^ rest);
    mass[mask]=mass[rest]+weights[i];
    internal[mask]=internal[rest]+weights[i]*mass[rest & masks[i]];
    independent[mask]=independent[rest] && !(rest & masks[i]);
  }
  const faces=[], histogram={};
  let interiors=0,stationary=0;
  for (let free=1;free<=all;free++) {
    if (!independent[free]) continue;
    const available=all ^ free, coords=elements(free);
    for (let full=available;;full=(full-1)&available) {
      const residual2=total-2*mass[full];
      if (0<residual2 && residual2<2*mass[free]) {
        interiors++;
        const d=mass[full & masks[coords[0]]];
        if (coords.every(i=>mass[full & masks[i]]===d)) {
          stationary++;
          const value2=2*internal[full]+residual2*d;
          assert(2*value2>=endpoint.minimum,'stationary face improves the global lower bound');
          if (2*value2===endpoint.minimum) {
            const dimension=coords.length-1;
            histogram[dimension]=(histogram[dimension]||0)+1;
            faces.push({full_mask:full,free_mask:free,full_vertices:elements(full),
                        free_vertices:coords,dimension,residual_twice:residual2,full_neighbor_weight:d});
          }
        }
      }
      if (!full) break;
    }
  }
  assert(faces.every(f=>f.dimension<=1),'unexpected higher-dimensional optimal face');
  const numericalVertices = new Map(endpoint.minimizers.map(v=>[faceKey(v.full,v.free),v]));
  const indices = new Map(), corners=[];
  for (const f of faces.filter(f=>f.dimension===0)) {
    const pin=numericalVertices.get(faceKey(f.full_mask,f.free_mask));
    assert(pin,'stationary face vertex missing from direct ordered endpoints');
    const id=corners.length;
    indices.set(key(pin.doubled),id);
    corners.push({id,full_mask:pin.full,pivot:f.free_vertices[0],doubled:pin.doubled,
                  incident_segments:endpoint.degree.get(key(pin.doubled))});
  }
  assert(indices.size===endpoint.minimizers.length,'missing stationary zero-faces');
  const segments=[];
  for (const f of faces.filter(f=>f.dimension===1)) {
    assert(endpoint.segments.has(faceKey(f.full_mask,f.free_mask)),'segment missing from midpoint census');
    const [i,j]=f.free_vertices, left=Math.max(0,f.residual_twice-2*weights[j]),
          right=Math.min(2*weights[i],f.residual_twice);
    assert(left<right,'empty open edge');
    const endpoints=[left,right].map(value=>{
      const x=vertices.map(k=>(f.full_mask & bit(k))?2*weights[k]:0);
      x[i]=value; x[j]=f.residual_twice-value;
      assert(indices.has(key(x)),'missing extremal boundary point');
      return indices.get(key(x));
    });
    segments.push({full_mask:f.full_mask,full_vertices:f.full_vertices,free_vertices:f.free_vertices,
      residual_twice:f.residual_twice,common_neighbor_weight:f.full_neighbor_weight,
      endpoint_ids:endpoints,endpoint_l1_distance_numerator:2*(right-left),
      endpoint_l1_distance_denominator:2*total});
  }
  assert(segments.length===endpoint.segments.size,'missing one-dimensional face');
  const isolated=corners.filter(v=>!v.incident_segments).map(v=>v.id);
  assert(2*segments.length+isolated.length===corners.length,'non-disjoint family of components');
  return {weights,total_weight:total,normalized_coordinate_denominator:2*total,
    minimum_doubled_coordinate_edge_polynomial:endpoint.minimum,
    normalized_minimum_numerator:endpoint.minimum,normalized_minimum_denominator:4*total*total,
    feasible_vertex_policies:endpoint.feasible,eligible_independent_interiors:interiors,
    stationary_interiors:stationary,optimal_relative_open_faces:histogram,
    components:{closed_segments:segments.length,isolated_points:isolated.length},
    minimizing_endpoints:corners,isolated_endpoint_ids:isolated,segments};
}

function census(masks,edges,regular) {
  assert(masks.length===13 && edges.length===28,'wrong graph');
  for(const i of vertices)for(const j of vertices) {
    const expected=edges.some(([a,b])=>(a===i&&b===j)||(a===j&&b===i));
    assert(Boolean(masks[i]&bit(j))===expected,'row mask differs from edge list');
  }
  const uniform=classify(vertices.map(()=>1),masks,edges);
  const weighted=classify(regular,masks,edges);
  assert(uniform.minimum_doubled_coordinate_edge_polynomial===12 && uniform.components.closed_segments===24
     && uniform.components.isolated_points===28,'unexpected uniform minimum set');
  assert(weighted.minimum_doubled_coordinate_edge_polynomial===88 && weighted.components.closed_segments===8
     && weighted.components.isolated_points===0,'unexpected regular minimum set');
  return {format:1,indexing:'zero-based FlatVega order',row_masks:masks,edges,uniform,regular:weighted};
}


// Independent ternary enumeration. Compute the objective directly on a rational
// point in every admissible stationary relative interior, using only the edge list.
function checkTernaryFaces(weights,edges,expected) {
  const n=weights.length, classification=Array(n).fill(0), coordinates=Array(n).fill(0);
  const sum=weights.reduce((s,q)=>s+q,0);
  const seen=new Set(), neighborMass=Array(n).fill(0), ways=3**n;
  let independentInteriors=0,stationary=0;
  for(let code=0;code<ways;code++){
    let digits=code,full=0,free=0,fullMass=0,freeMass=0;
    for(let i=0;i<n;i++) {
      const state=digits%3;digits=Math.floor(digits/3);classification[i]=state;
      if(state===1){full|=2**i;fullMass+=weights[i];}
      if(state===2){free|=2**i;freeMass+=weights[i];}
    }
    const residual2=sum-2*fullMass;
    if(!free || residual2<=0 || residual2>=2*freeMass)continue;
    let independent=true;
    neighborMass.fill(0);
    for(const [i,j] of edges){
      if(classification[i]===2&&classification[j]===2){independent=false;break;}
      if(classification[i]===1)neighborMass[j]+=weights[i];
      if(classification[j]===1)neighborMass[i]+=weights[j];
    }
    if(!independent)continue;
    independentInteriors++;
    let common=-1,equal=true;
    for(let i=0;i<n;i++)if(classification[i]===2){
      if(common<0) common=neighborMass[i];
      else if(neighborMass[i]!==common){equal=false;break;}
    }
    if(!equal)continue;
    stationary++;
    for(let i=0;i<n;i++) coordinates[i]=
       classification[i]===1?2*freeMass*weights[i]:classification[i]===2?residual2*weights[i]:0;
    const value=cost(coordinates,edges),bound=expected.minimum_doubled_coordinate_edge_polynomial*freeMass*freeMass;
    assert(Number.isSafeInteger(value)&&value>=bound,'direct relative-interior witness beat the threshold');
    if(value===bound)seen.add(faceKey(full,free));
  }
  const presumed=new Set(expected.minimizing_endpoints.map(v=>faceKey(v.full_mask,1<<v.pivot)));
  for(const s of expected.segments)presumed.add(faceKey(s.full_mask,s.free_vertices.reduce((m,i)=>m|bit(i),0)));
  assert(presumed.size===seen.size&&[...presumed].every(k=>seen.has(k)),'ternary and subset face listings disagree');
  assert(independentInteriors===expected.eligible_independent_interiors && stationary===expected.stationary_interiors,
         'ternary and subset face counts disagree');
  return {all_ternary_faces:ways,independent_feasible_interiors:independentInteriors,
          stationary_feasible_interiors:stationary,matching_minimizing_relative_interiors:seen.size};
}

function verifyRegularAscent(weights,masks,edges) {
  const direction=[-2,1,1,-2,4,0,0,1,0,0,1,-2,-2];
  const q=weights.map(v=>2*v), n=q.length, available=(1<<n)-1;
  const vertices=Array.from({length:n},(_,i)=>i);
  const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
  function rat(a,b) {
    if(b<0){a=-a;b=-b}
    const d=gcd(a,b);return [a/d,b/d];
  }
  const cmp=([a,b],[c,d]) => a*d-c*b;
  const ratMin=(a,b)=>cmp(a,b)<=0?a:b,ratMax=(a,b)=>cmp(a,b)>=0?a:b;
  const inside=(p,l,r)=>cmp(p,l)>=0&&cmp(p,r)<=0;
  const val=([c,b,a],[u,v])=>c*v*v+b*u*v+a*u*u;
  const flag=(m,i)=>Boolean(m&(1<<i));
  const support=m=>vertices.filter(i=>flag(m,i));
  const whole=[[0,1],[1,1]], cut=[2,5];
  const pieces=[{window:[whole[0],cut],target:[88,8,0],example:[3396,1]},
                {window:[cut,whole[1]],target:[104,-32,0],example:[848,5]}];
  function restrict(range,a,b) {
    if(!range)return null;
    if(!b)return a>=0?range:null;
    const root=rat(-a,b);
    const l=b>0?ratMax(range[0],root):range[0],r=b>0?range[1]:ratMin(range[1],root);
    return cmp(l,r)<=0?[l,r]:null;
  }
  function polynomial(full,pivot) {
    const F=support(full);let residual=[35,0],deg=[0,0],poly=[0,0,0];
    for(const i of F){residual[0]-=q[i];residual[1]-=direction[i];if(flag(masks[pivot],i)){deg[0]+=q[i];deg[1]+=direction[i]}}
    for(const [i,j] of edges){if(!flag(full,i)||!flag(full,j))continue;
      poly[0]+=q[i]*q[j];poly[1]+=q[i]*direction[j]+direction[i]*q[j];poly[2]+=direction[i]*direction[j];
    }
    poly[0]+=residual[0]*deg[0];poly[1]+=residual[0]*deg[1]+residual[1]*deg[0];poly[2]+=residual[1]*deg[1];
    let valid=restrict(whole,residual[0],residual[1]);
    valid=restrict(valid,q[pivot]-residual[0],direction[pivot]-residual[1]);
    return {poly,valid,residual};
  }
  const counts=pieces.map(()=>({overlapping_policies:0,endpoint_values:0,interior_minima:0,identical_on_whole_piece:0,touching_policies:0}));
  function directScore(full,pivot,t) {
    const capacity=q.map((v,i)=>v+t*direction[i]);
    const x=capacity.map((v,i)=>flag(full,i)?v:0);
    x[pivot]=35-x.reduce((s,v)=>s+v,0);
    return edges.reduce((s,[i,j])=>s+x[i]*x[j],0);
  }
  let enumerated=0,nonempty=0,maxInteger=0,polynomialEvaluations=0;
  const record=x=>{if(!Number.isSafeInteger(x))throw Error('nonintegral comparison');maxInteger=Math.max(maxInteger,Math.abs(x));return x;};
  for(const pivot of vertices)for(let full=0;full<=available;full++) {
    if(flag(full,pivot))continue;
    enumerated++;
    const {poly,valid}=polynomial(full,pivot);
    for(const t of [-1,0,1]) {
      const direct=directScore(full,pivot,t);
      if(poly[0]+t*poly[1]+t*t*poly[2]!==direct)throw Error('literal 28-edge polynomial does not match');
      polynomialEvaluations++;
    }
    if(!valid)continue;
    nonempty++;
    for(let j=0;j<2;j++){
      const {window,target}=pieces[j],row=counts[j],l=ratMax(window[0],valid[0]),r=ratMin(window[1],valid[1]);
      if(cmp(l,r)>0)continue;
      const diff=poly.map((z,k)=>z-target[k]);row.overlapping_policies++;
      const values=[record(val(diff,l)),record(val(diff,r))];row.endpoint_values+=2;
      if(diff[2]>0){const t=rat(-diff[1],2*diff[2]);if(cmp(t,l)>0&&cmp(t,r)<0){values.push(record(val(diff,t)));row.interior_minima++}}
      if(values.some(z=>z<0))throw Error('negative at original mask '+full+' pivot '+pivot+' on branch '+j);
      if(values.includes(0))row.touching_policies++;
      if(diff.every(z=>z===0)&&inside(window[0],...valid)&&inside(window[1],...valid))row.identical_on_whole_piece++;
    }
  }
  const attaining=pieces.map(({window,target,example:[full,pivot]})=>{
    const {poly,valid,residual}=polynomial(full,pivot);
    if(poly.some((c,i)=>c!==target[i])||!inside(window[0],...valid)||!inside(window[1],...valid))throw Error('physical candidate fails');
    return {full_mask:full,full_vertices:support(full),pivot,feasible:valid,residual,edge_polynomial:poly,window};
  });
  return {format:1,direction,base_numerators:q,capacity_denominator:70,half_mass_numerator:35,
    normalized_energy_denominator:4900,packed_policy_count:enumerated,policies_feasible_somewhere:nonempty,
    comparisons_by_piece:counts,attaining,direct_graph_polynomial_evaluations:polynomialEvaluations,
    largest_direct_signed_integer_evaluated:maxInteger,
    switch_parameter:cut,peak_exact_rational:[114,6125]};
}

const worker=resolve(dirname(fileURLToPath(import.meta.url)),'../../..');
const pins={
  uniform:['uniform-two/UniformTwo.lean','eb5c4a3fe86306480feed689bce2ea7f66c8cd79bd8bdc9f34547ec6ebcc84cb'],
  regular:['notes/vega-uniform/regular-center/RegularCenterKernel.lean','189965acfd574fb90f0bdd76f8888ff0e68e7e311e40a535b671927edb0ff1be'],
  primitive:['notes/c00-sharpness/C00PrimitiveGuard.lean','680f3e5fcf2698f80a6c54912f2a59456f084c0c6ee78410326302b82b34324b'],
  regular_policy_audit:['notes/vega-uniform/regular-center/regular-policy-bridge.json','06be703f690b40d37a7345c90472dd3763552d00018a9cef5eee2aecbd0c7051']
};
const inputs={};
for(const [name,[path,digest]] of Object.entries(pins)){
  const src=readFileSync(resolve(worker,path));
  assert(createHash('sha256').update(src).digest('hex')===digest,'original source changed: '+path);
  inputs[name]=src.toString();
}
const masks=JSON.parse(inputs.uniform.match(/def adjacencyMasks : List Nat := (\[[0-9, ]+\])/)[1]);
const edges=[...inputs.uniform.match(/def undirectedEdges[^\n]+/)[0].matchAll(/\((\d+),\s*(\d+)\)/g)]
    .map(([,a,b])=>[Number(a),Number(b)]);
function readNatCases(text,name) {
  const section=text.slice(text.indexOf('def '+name+' ')).split(/\n(?:def |theorem |\n)/)[0];
  const cases=[...section.matchAll(/\|\s+(\d+)\s*=>\s*(\d+)/g)];
  assert(cases.length===13 && cases.every((row,i)=>Number(row[1])===i),'bad cases for '+name);
  return cases.map(row=>Number(row[2]));
}
const reference=JSON.parse(inputs.regular_policy_audit).integer_replay;
assert(JSON.stringify(readNatCases(inputs.primitive,'rowMask'))===JSON.stringify(masks),'independent primitive graph differs');
assert(reference.source_regular_center_sha256===pins.regular[1] && reference.source_primitive_graph_sha256===pins.primitive[1],
       'the regular arithmetic receipt names different source');
assert(JSON.stringify(reference.row_masks)===JSON.stringify(masks),'two original graph orders differ');
const q=readNatCases(inputs.regular,'capacity');
assert(JSON.stringify(q)===JSON.stringify(reference.original_capacity_numerators),'capacity auditor and Lean table disagree');
assert(JSON.stringify(q)==='[1,3,3,1,3,4,4,3,4,4,3,1,1]' && reference.original_capacity_denominator===35,
       'different regular capacity');
const mode=process.argv[2] || 'faces';
let report;
if(mode==='faces'){
  report=census(masks,edges,q);
  for(const tag of ['uniform','regular'])
    report[tag].independent_ternary_replay=checkTernaryFaces(report[tag].weights,edges,report[tag]);
}else if(mode==='ascent'){
  report=verifyRegularAscent(q,masks,edges);
}else{
  throw Error('usage: node classify.mjs [faces|ascent]');
}
report.input_sources=Object.fromEntries(Object.entries(pins).map(([name,[path,sha256]])=>[name,{path,sha256}]));
process.stdout.write(JSON.stringify(report,null,2)+'\n');
