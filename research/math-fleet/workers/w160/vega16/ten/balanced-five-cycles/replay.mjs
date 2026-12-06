import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

function verifyCycleObstructions(P,T,certificates) {
 const check=(ok,why)=>{if(!ok)throw Error(why)},norm=60,bound=144;check(P.scale===norm,'wrong scale');
 const E=P.graphs.find(x=>x.key===P.target).edges;
 const energy=(h,k)=>E.reduce((s,[i,j])=>s+h[i]*k[j]+h[j]*k[i],0);
 const cycleVertices=[],pools={};
 for(const [id,v]of P.vertices.entries()){
  const supp=v.flatMap((w,i)=>w===12?[i]:[]);if(supp.length!==5||v.some(w=>w!==0&&w!==12))continue;
  if(!supp.every(i=>E.filter(([a,b])=>a===i&&supp.includes(b)||b===i&&supp.includes(a)).length===2))continue;
  const all=new Map();for(let mask=0;mask<1024;mask++){const h=v.map((w,i)=>mask>>i&1?w:0),u=30-h.reduce((a,b)=>a+b,0);if(u<0)continue;
   for(let i=0;i<10;i++)if(!(mask>>i&1)&&u<=v[i]){h[i]=u;all.set(h.join(','),h.slice());h[i]=0;}}
  check(all.size===30,'five-cycle extreme half count');const values=[...all.values()];check(Math.min(...values.map(h=>energy(h,h)))===bound,'five-cycle minimum');pools[id]=values.filter(h=>energy(h,h)===bound);check(pools[id].length===10,'optimal extreme half count');cycleVertices.push(id);
 }
 const nb=Object.fromEntries(cycleVertices.map(i=>[i,[]])),C={};let pairCount=0,forced=0;
 for(const i of cycleVertices)for(const j of cycleVertices)if(i>j){const m=pools[i].map(x=>pools[j].map(y=>energy(x,y)));C[i+','+j]=m;pairCount++;if(Math.min(...m.flat())!==bound)continue;
  const p=m.map(row=>row.flatMap((x,a)=>x===bound?[a]:[]));check(p.every(z=>z.length===1)&&new Set(p.flat()).size===10,'compatibility must be a permutation');const f=p.flat();nb[i].push([j,f]);nb[j].push([i,Array.from({length:10},(_,s)=>f.indexOf(s))]);forced++;}
 function components(I){const inside=new Set(I),done=new Set(),out=[];for(const k of I){if(done.has(k))continue;const ids=[k],maps={[k]:Array.from({length:10},(_,s)=>s)},allowed=Array(10).fill(true);done.add(k);
  for(let l=0;l<ids.length;l++)for(const [j,p]of nb[ids[l]])if(inside.has(j)){const q=maps[ids[l]].map(s=>p[s]);if(!done.has(j)){done.add(j);ids.push(j);maps[j]=q}else for(let s=0;s<10;s++)if(maps[j][s]!==q[s])allowed[s]=false;}
  out.push({ids,maps,states:allowed.flatMap((v,s)=>v?[s]:[])});}return out;}
 const whole=components(cycleVertices),summary=[];check(whole.length===1&&whole[0].states.length===0,'full permutation obstruction');
 for(const o of certificates){const ids=o.vertices;check(new Set(ids).size===ids.length&&ids.every(v=>T.simplices[o.root].includes(v)&&pools[v]),'restriction to actual root');check(o.weights.length>0&&o.weights.every(([i,j,w])=>ids.includes(i)&&ids.includes(j)&&i>j&&Number.isSafeInteger(w)&&w>0),'positive integer coefficients');
  const blocks=components(ids),as={},expect=o.weights.reduce((s,z)=>s+4*z[2],0);
  let margin=Infinity,nStates=0;function visit(k){if(k===blocks.length){let sum=0;for(const [i,j,z]of o.weights){const entry=C[i+','+j][as[i]][as[j]];check(entry%36===0,'exact reduced scale');sum+=z*(entry/36);}check(Number.isSafeInteger(sum),'integer overflow');margin=Math.min(margin,sum-expect);nStates++;return}
   const g=blocks[k];for(const s of g.states){for(const j of g.ids)as[j]=g.maps[j][s];visit(k+1);}}visit(0);check(nStates===o.states&&margin===o.gap&&margin>0,'dual verification');summary.push([o.root,ids.length,nStates,margin]);}
 return {balanced_five_cycle_vertices:cycleVertices.length,extreme_half_vectors:30*cycleVertices.length,optimal_extreme_half_vectors:10*cycleVertices.length,vertex_pairs:pairCount,tight_permutations:forced,globally_compatible_selectors:0,dual_cases:summary};}

function read(file,sha){const b=readFileSync(new URL(file,import.meta.url));if(createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex')!==sha)throw Error(file);return JSON.parse(b)}
const result=verifyCycleObstructions(read('../polytope.json','147a8b576d5cbc480925b2a558ae83a712ed0213'),read('../triangulation.json','6d0564e4551d907108e911253a353e72c5e126cd'),read('certificates.json','1c184bd1ffd33e46148e69e34ca8a3edd891eedb'));
if(JSON.stringify(result)!==JSON.stringify(read('receipt.json','c8a2f45760efaa30f5a7081dd961537c54a3452a')))throw Error('receipt mismatch');
console.log(JSON.stringify(result,null,2));
