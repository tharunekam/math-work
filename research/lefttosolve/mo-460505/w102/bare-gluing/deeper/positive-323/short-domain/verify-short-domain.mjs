import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';

// Usage: node verify-short-domain.mjs [direct-census.json] [rigid-bose-screen.json]
// Both the direction screen and the certificate replay use only the bare specimen.

function scanShortDirections(sample) {
  const order = 2187;
  const add = new Int16Array(order * order);
  const difference = new Int16Array(order * order);
  const opposite = new Int16Array(order);
  const representative = new Int16Array(order);
  for (let x = 0; x < order; x++) {
    for (let y = 0; y < order; y++) {
      add[x * order + y] = 3 * add[Math.floor(x / 3) * order + Math.floor(y / 3)] + (x + y) % 3;
    }
  }
  for (let x = 0; x < order; x++) {
    opposite[x] = add[x * order + x];
    representative[x] = Math.min(x, opposite[x]);
  }
  for (let x = 0; x < order; x++) {
    for (let y = 0; y < order; y++) {
      difference[x * order + y] = add[x * order + opposite[y]];
    }
  }

  const defects = new Int16Array(order).fill(-1);
  defects[1] = defects[2] = 0;
  const structuralHoles = new Set();
  for (const triple of sample.specification) {
    const points = triple.map((index, position) => {
      const horizontal = sample.rows[index].reduce((value, digit) => 3 * value + digit, 0);
      return 3 * horizontal + (sample.phases[index] + Number(position === 2)) % 3;
    });
    const sum = add[points[0] * order + add[points[1] * order + points[2]]];
    structuralHoles.add(representative[sum]);
    for (let side = 0; side < 3; side++) {
      const d = difference[points[side] * order + points[(side + 1) % 3]];
      if (defects[d] >= 0 && defects[d] !== sum) throw Error('Conflicting prescribed lines');
      defects[d] = defects[opposite[d]] = sum;
    }
  }
  const candidates = [];
  for (let d = 1; d < order; d++) {
    if (d < opposite[d] && defects[d] < 0 && d !== 1446) candidates.push(d);
  }
  if (candidates.length !== 983 || structuralHoles.size !== 36 || defects.filter(t => t >= 0).length !== 218) {
    throw Error('Input is outside the specimen-323 domain');
  }

  const open = new Uint8Array(order);
  for (const d of candidates) open[d] = 1;
  const witnesses = {};
  const marks = new Int32Array(order);
  const touched = new Int32Array(order);
  const barePoints = new Int16Array(28);
  const extendedPoints = new Int16Array(28);
  const potentiallyEffectiveDirections = new Int16Array(351); // at most C(27,2)
  let generation = 0;
  let triangleRepresentatives = 0;
  let conditionalTriangles = 0;

  function comesBefore(x, y, a, b) {
    const first = Math.min(x, y);
    return first < a || (first === a && Math.max(x, y) < b);
  }
  for (let a = 1; a < order; a++) {
    for (let b = a + 1; b < order; b++) {
      // Every unordered triangle can be rooted at any of its three vertices.
      // Keep the least sorted pair of translated nonzero coordinates.
      const ba = difference[b * order + a];
      if (comesBefore(opposite[a], ba, a, b) || comesBefore(opposite[b], opposite[ba], a, b)) continue;
      triangleRepresentatives++;
      const bareGeneration = ++generation;
      barePoints[0] = 0;
      barePoints[1] = a;
      barePoints[2] = b;
      marks[0] = marks[a] = marks[b] = bareGeneration;
      let bareCount = 3;
      let directionCount = 0;
      let bareHasUnknownJoin = false;

      // Any first change caused by assuming d short must occur at a pair in
      // the originally generated hull. Rechecking just the unknown differences
      // of its pairs is therefore exhaustive. Closing again from the original
      // seed also detects a hull made fully determined without a new point.
      for (let i = 1; i < bareCount; i++) {
        for (let j = 0; j < i; j++) {
          const x = barePoints[i], y = barePoints[j];
          const delta = difference[x * order + y];
          const sum = defects[delta];
          if (sum < 0) {
            bareHasUnknownJoin = true;
            const d = representative[delta];
            if (open[d] && touched[d] !== bareGeneration) {
              touched[d] = bareGeneration;
              potentiallyEffectiveDirections[directionCount++] = d;
            }
            continue;
          }
          const z = difference[sum * order + add[x * order + y]];
          if (marks[z] === bareGeneration) continue;
          if (bareCount === 27) throw Error('Bare triangle already forces 28 points');
          marks[z] = bareGeneration;
          barePoints[bareCount++] = z;
        }
      }
      if (!bareHasUnknownJoin && bareCount > 3 && bareCount < 27) {
        throw Error('Unextended bare triangle already generates a small closed subsystem');
      }
      for (let k = 0; k < directionCount; k++) {
        const d = potentiallyEffectiveDirections[k];
        const extendedGeneration = ++generation;
        marks[0] = marks[a] = marks[b] = extendedGeneration;
        extendedPoints[0] = 0;
        extendedPoints[1] = a;
        extendedPoints[2] = b;
        let extendedCount = 3;
        let unknownJoin = false;
        conditionalTriangles++;
        close: for (let i = 1; i < extendedCount; i++) {
          for (let j = 0; j < i; j++) {
            const x = extendedPoints[i], y = extendedPoints[j];
            const delta = difference[x * order + y];
            const sum = representative[delta] === d ? 0 : defects[delta];
            if (sum < 0) {
              unknownJoin = true;
              continue;
            }
            const z = difference[sum * order + add[x * order + y]];
            if (marks[z] === extendedGeneration) continue;
            marks[z] = extendedGeneration;
            extendedPoints[extendedCount++] = z;
            if (extendedCount === 28) break close;
          }
        }
        const tooLarge = extendedCount === 28;
        const tooSmall = !unknownJoin && extendedCount > 3 && extendedCount < 27;
        if (tooLarge || tooSmall) {
          open[d] = 0;
          witnesses[d] = [tooLarge ? 1 : 2, a, b, extendedCount];
        }
      }
    }
  }
  for (const d of structuralHoles) {
    if (!witnesses[d]) throw Error('A known long-orbit hole escaped the direct screen');
  }
  return {
    all_candidates: candidates,
    canonical_rejection_witnesses: witnesses,
    triangle_representatives: triangleRepresentatives,
    conditional_triangle_runs: conditionalTriangles
  };
}

function proveUnaryShort(spec, domain) {
 const integer=v=>v.reduce((n,d)=>3*n+d,0);
 const key=(v,w,op)=>integer(v.map((x,i)=>(x+op*w[i]+3)%3));
 const vectors=Array.from({length:2187},(_,n)=>[729,243,81,27,9,3,1].map(p=>Math.floor(n/p)%3));
 const plus=(x,y)=>key(vectors[x],vectors[y],1);
 const minus=(x,y)=>key(vectors[x],vectors[y],-1);
 const check=(v,msg)=>{if(!v)throw Error(msg)};
 const base=new Map([[1,0],[2,0]]), holes=[], data=spec.specification;
 for(let i=0;i<data.length;i++){
  const seed=data[i].map((point,j)=>integer([...spec.rows[point],(spec.phases[point]+(j===2?1:0))%3]));
  const sum=plus(seed[0],plus(seed[1],seed[2]));
  const arm=minus(seed[0],seed[1]);
  for(const x of seed)for(const y of seed)if(x!==y){
   const d=minus(x,y);check(!base.has(d)||base.get(d)===sum,'inconsistent base line');base.set(d,sum);
  }
  holes.push({orbit:i,projective_direction:Math.min(sum,minus(0,sum)),sum,arm});
 }
 check(base.size===218&&domain.all_candidates.length===983&&spec.rows.length===9,'wrong input');
 const physical=[], structural=[];let totalJoins=0,totalPairs=0;
 function replay(d,seed,code,size){
  const table=new Map(base),nd=minus(0,d);check(!table.has(d)&&d<nd,'hypothesis already fixed');
  table.set(d,0);table.set(nd,0);
  const seedSum=plus(seed[0],plus(seed[1],seed[2]));
  const knownPair=seed.flatMap((x,i)=>seed.slice(0,i).map(y=>[x,y])).find(([x,y])=>table.has(minus(x,y))&&table.get(minus(x,y))!==seedSum);
  check(knownPair,'could not verify seed noncollinearity');
  const points=new Set(seed),joins=[];
  while(points.size<28){
   const round=[...points].sort((a,b)=>a-b),initial=points.size;
   outer:for(let i=0;i<round.length;i++)for(let j=i+1;j<round.length;j++){
    const x=round[i],y=round[j],v=table.get(minus(x,y));if(v===undefined)continue;
    const z=minus(v,plus(x,y));if(points.has(z))continue;
    points.add(z);joins.push([x,y,z]);if(points.size===28)break outer;
   }
   if(points.size===initial)break;
  }
  check(points.size===size,'physical closure differs from scanner');
  const certificate={seed,noncollinear_pair:[...knownPair,table.get(minus(...knownPair))],joins};
  let allPairs=0;
  if(code===2){
   check(points.size>3&&points.size<27,'improper closed subset');
   const P=certificate.closed_points=[...points].sort((a,b)=>a-b);
   for(let i=0;i<P.length;i++)for(let j=0;j<i;j++){
    const t=table.get(minus(P[i],P[j]));
    check(t!==undefined&&points.has(minus(t,plus(P[i],P[j]))),'closed-subsystem test failed');
    allPairs++;
   }
   certificate.closed_pairs_verified=allPairs;
  }else check(code===1&&points.size===28&&joins.length===25,'not an oversized triangle');
  return {certificate,allPairs};
 }
 for(const d of domain.all_candidates){
  const witness=domain.canonical_rejection_witnesses[d];if(!witness)continue;
  const [code,a,b,size]=witness;
  const {certificate,allPairs}=replay(d,[0,a,b],code,size);
  physical.push({direction:d,code,opposite:minus(0,d),hull_size:size,certificate});
  totalJoins+=certificate.joins.length;totalPairs+=allPairs;
 }
 for(const row of holes){
  const {projective_direction:d,sum:t,arm:u}=row;
  const {certificate}=replay(d,[0,u,t],2,9);
  const span=new Set([0,t,minus(0,t)].flatMap(x=>[0,u,minus(0,u)].map(y=>plus(x,y))));
  check(span.size===9&&certificate.closed_points.every(x=>span.has(x)),'closed span mismatch');
  structural.push({...row,span:[...span].sort((a,b)=>a-b),seed:[0,u,t],closed_pairs_verified:36});
 }
 return {physical,structural,independent_replay:{mandatory_join_steps:totalJoins,final_small_hull_pairs:totalPairs,
         additional_structural_hole_pairs:36*36}};
}

const receipt = JSON.parse(readFileSync(process.argv[2] ?? new URL('./direct-census.json', import.meta.url), 'utf8'));
assert.equal(receipt.sample, 323);
assert.equal(receipt.input_source_commit, 'b64214ec2bc8459016e98b38bdd3a4be5cb333ce');
assert.equal(receipt.original_catalogue_git_blob, '5ef40b2fcd50d12856f7ec68df99b7134bb1e2ce');
if (process.argv[3]) {
  const bytes = readFileSync(process.argv[3]);
  const id = createHash('sha1').update('blob ' + bytes.length + '\0').update(bytes).digest('hex');
  assert.equal(id, receipt.original_catalogue_git_blob);
  assert.deepEqual(JSON.parse(bytes).survivors[323], receipt.sample_record);
}
const domain = scanShortDirections(receipt.sample_record);
const replay = proveUnaryShort(receipt.sample_record, domain);
const failed = replay.physical.map(item => item.direction);
const passed = domain.all_candidates.filter(d => !domain.canonical_rejection_witnesses[d]);
assert.deepEqual(failed, receipt.excluded_short_directions);
assert.deepEqual(passed, receipt.surviving_direct_directions);
assert.deepEqual(replay.physical, receipt.physical_certificates);
assert.deepEqual(replay.structural, receipt.structural_holes);
assert.deepEqual(replay.independent_replay, receipt.independent_replay);
assert.equal(domain.triangle_representatives, receipt.triangle_translation_representatives);
assert.equal(domain.conditional_triangle_runs, receipt.conditional_triangle_runs);
assert.equal(domain.all_candidates.length, receipt.covered_short_hypotheses);
assert.equal(replay.structural.length, receipt.structural_hole_count);
assert.equal(failed.length - replay.structural.length, receipt.excluded_beyond_structural_holes);
assert.deepEqual(receipt.status_histogram, {
  oversized_triangle: replay.physical.filter(item => item.code === 1).length,
  closed_subsystem: replay.physical.filter(item => item.code === 2).length,
  survived_direct_screen: passed.length
});
assert.equal(receipt.ambient_completion_proved, false);
console.log(JSON.stringify({directions: domain.all_candidates.length, ...receipt.status_histogram, ...replay.independent_replay}));
