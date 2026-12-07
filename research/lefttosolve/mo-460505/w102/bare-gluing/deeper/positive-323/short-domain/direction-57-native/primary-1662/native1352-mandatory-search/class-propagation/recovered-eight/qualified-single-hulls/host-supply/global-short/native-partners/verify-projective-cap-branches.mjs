import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
import { dirname, join } from 'node:path';
import { pathToFileURL } from 'node:url';

// In the ordered partition, every cap takes at most one point from each group.
// For every last occupied group whose prefix could meet the target, check all
// choices of its last point and restrict to the compatible earlier points.
export function verifyProjectiveBranchProof(document){
  const seed=document.required, goal=document.target, steps=document.trace;
  const packed=document.preorder_base64!==undefined;
  const encoded=packed?decode64(document.preorder_base64):null;
  let position=0;
  function decode64(text){const abc="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";if(typeof text!=='string'||text.length%4)throw Error('invalid base64');const out=[];for(let i=0;i<text.length;i+=4){const a=abc.indexOf(text[i]),b=abc.indexOf(text[i+1]),c=text[i+2]==='='?0:abc.indexOf(text[i+2]),d=text[i+3]==='='?0:abc.indexOf(text[i+3]);if(Math.min(a,b,c,d)<0)throw Error('invalid base64');out.push((a<<2)|(b>>4));if(text[i+2]!=='=')out.push(((b&15)<<4)|(c>>2));if(text[i+3]!=='=')out.push(((c&3)<<6)|d);}return Uint8Array.from(out);}
  function byte(){if(position>=encoded.length)throw Error('truncated packed tree');return encoded[position++];}
  function word(){return byte()+256*byte();}
  function takePacked(pending){const chosen=word()-1,count=word(),points=Array.from(pending).sort((a,b)=>a-b);if(count!==points.length)throw Error('bad stored candidate count');const ends=Array.from({length:Math.ceil(count/8)},byte);if(count%8 && ends.length && (ends[ends.length-1]>>(count%8)))throw Error('unused mask bits');const groups=[];let group=[];for(let i=0;i<count;i++){let index=count<=256?byte():word();if(index>=count)throw Error('invalid permutation index');group.push(points[index]);if(ends[i>>3]&(1<<(i&7))){groups.push(group);group=[];}}if(group.length)throw Error('missing last group boundary');return [chosen,groups];}
  if(!Array.isArray(seed)||!Number.isInteger(goal)||goal<=seed.length||(!packed&&!Array.isArray(steps)))throw Error('invalid header');
  // Enumerate ternary coordinates digitwise and use the smaller of the two representatives of a projective point.
  const digits=Array.from({length:2187},(_,v)=>Array.from({length:7},(_,i)=>Math.floor(v/3**i)%3));
  function encode(row){return row.reduceRight((v,a)=>3*v+a,0);}
  const negative=digits.map(v=>encode(v.map(d=>(3-d)%3))), canonical=negative.map((w,x)=>Math.min(x,w));
  const universe=canonical.filter((x,i)=>x===i&&i>0);
  function otherPoints(x,y){
    const a=digits[x],b=digits[y];
    return [canonical[encode(a.map((v,i)=>(v+b[i])%3))],canonical[encode(a.map((v,i)=>(v+2*b[i])%3))]];
  }
  const set=new Set(seed);
  if(set.size!==seed.length||seed.some(x=>!universe.includes(x)))throw Error('seed is not a distinct canonical list');
  const forbidden=new Set(seed);
  for(let i=0;i<seed.length;i++)for(let j=0;j<i;j++)for(const z of otherPoints(seed[i],seed[j])){
    if(set.has(z))throw Error('three seed points on a line');
    forbidden.add(z);
  }
  const opt=universe.filter(v=>!forbidden.has(v));let cursor=0,checkedEdges=0,leaves=0,depth=0,branchEdges=0;
  function conflict(x,y){return otherPoints(x,y).some(z=>set.has(z));}
  function check(pending,pick){
    if(!packed&&cursor>=steps.length)throw Error('truncated proof');
    const item=packed?takePacked(pending):steps[cursor];cursor++;if(!Array.isArray(item)||item.length!==2||item[0]!==pick||!Array.isArray(item[1]))throw Error('unexpected branch');
    const groups=item[1],order=groups.flat();
    if(order.length!==pending.size||new Set(order).size!==pending.size||order.some(x=>!pending.has(x)))throw Error('partition differs from admissible set');
    for(const group of groups){
      if(!Array.isArray(group)||!group.length)throw Error('empty group');
      for(let i=0;i<group.length;i++)for(let j=0;j<i;j++){
        if(!conflict(group[i],group[j]))throw Error('clique edge lacks required collinear point');
        checkedEdges++;
      }
    }
    const k=set.size;depth=Math.max(depth,k);
    if(k>=goal)throw Error('a target-size cap was reached');
    if(k+groups.length<goal){leaves++;return;}
    let end=order.length;
    for(let c=groups.length-1;c>=0;c--){
      // An extension with its last occupied clique at c has at most c+1 further points.
      if(k+c+1<goal)break;
      for(let j=groups[c].length-1;j>=0;j--){
        const v=order[--end];
        if(v!==groups[c][j])throw Error('bad linearization');
        const next=new Set();for(let i=0;i<end;i++)if(!conflict(order[i],v))next.add(order[i]);
        branchEdges++;set.add(v);check(next,v);set.delete(v);
      }
    }
  }
  check(new Set(opt),-1);if(packed?position!==encoded.length:cursor!==steps.length)throw Error('unused trailing nodes');
  return {required_points:seed.length,optional_points:opt.length,target_excluded:goal,upper_bound:goal-1,proof_nodes:cursor,last_point_branches:branchEdges,clique_capacity_leaves:leaves,verified_clique_edges:checkedEdges,largest_forced_set:depth};
}

export function verifyCompleteExtension(base,points){if(!Array.isArray(base)||!Array.isArray(points))throw Error('expected arrays');const digits=Array.from({length:2187},(_,x)=>Array.from({length:7},(_,i)=>Math.floor(x/3**i)%3));function num(a){return a.reduceRight((n,v)=>n*3+v,0);}const inverse=digits.map(a=>num(a.map(d=>(3-d)%3))),norm=x=>Math.min(x,inverse[x]);const ambient=inverse.map((_,i)=>i).filter(i=>i>0&&norm(i)===i),S=new Set(points);
if(S.size!==points.length||!base.every(x=>S.has(x))||points.some(x=>!ambient.includes(x)))throw Error('cap inclusion or coordinate error');
const mult=new Map;let pairs=0;
for(let i=0;i<points.length;i++)for(let j=0;j<i;j++){
 const r=digits[points[i]],s=digits[points[j]];for(let t of [1,2]){const z=norm(num(r.map((v,k)=>(v+t*s[k])%3)));if(S.has(z))throw Error('collinear triple');mult.set(z,(mult.get(z)||0)+1);}pairs++;}
const free=ambient.filter(x=>!S.has(x)&&!mult.has(x)),hist={};for(const [,m] of mult)hist[m]=(hist[m]||0)+1;
return {base_points:base.length,cap_size:S.size,secant_lines:pairs,optional_points_after_secants:free.length,complete:free.length===0,points_on_secants_outside_cap:mult.size,secant_count_histogram:hist};}

export function capGeometryShape(points){const digits=x=>Array.from({length:7},()=>{let e=x%3;x=Math.floor(x/3);return e});const vecs=Array.from({length:2187},(_,x)=>digits(x));const num=v=>v.reduceRight((n,a)=>n*3+a,0);const forms=vecs.map((x,i)=>[x,i]).filter(([x,i])=>i>0&&i< num(x.map(v=>(3-v)%3)));const shapes={};let max=-1,min=100000,sec=0,first=0,second=0;for(const [y] of forms){const a=points.filter(x=>vecs[x].reduce((n,v,i)=>n+v*y[i],0)%3===0).length;shapes[a]=(shapes[a]||0)+1;max=Math.max(max,a);min=Math.min(min,a);first+=a;second+=a*(a-1);}const bin=(points.length*(points.length-1))*121;if(forms.length!==1093||first!==points.length*364||second!==bin)throw Error('hyperplane double count');return {hyperplane_intersection_spectrum:shapes,min,max,projective_span_dimension:max===points.length?'at most five':6,first_moment:first,second_factorial_moment:second};}

export function verifyWeightedProjectiveCover(doc){const S=new Set(doc.required),N=2187;
 function add(x,y){let d=0,m=1;for(let i=0;i<7;i++){d+=m*((x%3+y%3)%3);m*=3;x=Math.floor(x/3);y=Math.floor(y/3);}return d;}
 const neg=Array.from({length:N},(_,i)=>add(i,i)),rep=x=>Math.min(x,neg[x]);const U=Array.from({length:N-1},(_,i)=>i+1).filter(x=>rep(x)===x);if(S.size!==doc.required.length||doc.required.some(x=>!U.includes(x)))throw Error('invalid required points');
 function others(x,y){return [rep(add(x,y)),rep(add(x,neg[y]))];}
 const blocked=new Set(S);const seed=doc.required;for(let i=0;i<seed.length;i++)for(let j=0;j<i;j++)for(const p of others(seed[i],seed[j])){if(S.has(p))throw Error('collinear seed');blocked.add(p);}
 const potential=U.filter(x=>!blocked.has(x)),coverage=new Map(potential.map(x=>[x,0]));
 const scale=doc.scale;if(!Number.isSafeInteger(scale)||scale<=0)throw Error('positive integer scale required');let budget=0,units=0,two=0,pairChecks=0,tripleChecks=0;
 for(const [w,c,L] of doc.weighted_groups){if(!Number.isSafeInteger(w)||w<=0||(c!==1&&c!==2)||!Array.isArray(L)||!L.length||new Set(L).size!==L.length||L.some(x=>!coverage.has(x)))throw Error('invalid integer group or weight');
  const bad=(x,y)=>others(x,y).some(z=>S.has(z));if(c===1){units++;for(let i=0;i<L.length;i++)for(let j=0;j<i;j++){pairChecks++;if(!bad(L[i],L[j]))throw Error('unproved clique capacity');}}
  else{two++;for(let i=0;i<L.length;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){tripleChecks++;if(!bad(L[i],L[j])&&!bad(L[j],L[k])&&!bad(L[i],L[k]))throw Error('independent triple in capacity-two group');}}
  for(const x of L)coverage.set(x,coverage.get(x)+w);budget+=w*c;
 }
 const minimum=Math.min(...coverage.values());if(!Number.isSafeInteger(budget)||minimum<scale)throw Error('uncovered points or unsafe budget');
 return {required_points:S.size,optional_points:potential.length,integer_budget:budget,minimum_weight_per_point:minimum,scale,capacity_one_groups:units,capacity_two_groups:two,checked_pairs:pairChecks,checked_triples:tripleChecks,upper_bound:S.size+Math.floor(budget/scale)};
}

function verifyRaw(bytes, claimedLength, digest) {
  if (bytes.length !== claimedLength || createHash('sha256').update(bytes).digest('hex') !== digest) {
    throw Error('stored byte length or SHA-256 mismatch');
  }
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const path = process.argv[2];
  const source = JSON.parse(readFileSync(path, 'utf8'));
  if (source.preorder_shards) {
    const chunks = source.preorder_shards.map(entry => {
      if (!/^[a-zA-Z0-9_-]+\.json$/.test(entry.file)) throw Error('unexpected shard filename');
      const shard = JSON.parse(readFileSync(join(dirname(path), entry.file), 'utf8'));
      const bytes = Buffer.from(shard.preorder_base64, 'base64');
      verifyRaw(bytes, entry.bytes, entry.sha256);
      return bytes;
    });
    source.preorder_base64 = Buffer.concat(chunks).toString('base64');
  }
  if (source.preorder_base64 !== undefined) {
    verifyRaw(Buffer.from(source.preorder_base64,'base64'), source.preorder_raw_bytes, source.preorder_sha256);
  }
  const result = source.weighted_groups ? verifyWeightedProjectiveCover(source) : Array.isArray(source.points) ? verifyCompleteExtension(source.required,source.points) : verifyProjectiveBranchProof(source);
  if (source.projective_invariants && JSON.stringify(capGeometryShape(source.points || source.required)) !== JSON.stringify(source.projective_invariants)) throw Error('projective invariants differ');
  console.log(JSON.stringify(result));
}
