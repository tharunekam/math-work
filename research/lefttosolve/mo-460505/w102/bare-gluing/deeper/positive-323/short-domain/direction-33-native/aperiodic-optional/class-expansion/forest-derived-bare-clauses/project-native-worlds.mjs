import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync,writeFileSync} from 'node:fs';
import {deflateSync} from 'node:zlib';
import {compactPrimary} from '../all-vector-190/compact-primary.mjs';

const sha=b=>createHash('sha256').update(b).digest('hex');
const A=new URL('../',import.meta.url),read=rel=>readFileSync(new URL(rel,A));
const json=rel=>JSON.parse(read(rel));
const [ks,partitionFile,clausesFile,priorRaw,rulesFile,out,physicalBankPath]=process.argv.slice(2),k=Number(ks);
assert([1660,1664].includes(k)&&out);
const partRaw=readFileSync(partitionFile),clausesRaw=readFileSync(clausesFile),prior=Uint8Array.from(readFileSync(priorRaw)),rulesRaw=readFileSync(rulesFile);
const partition=JSON.parse(partRaw),doc=JSON.parse(clausesRaw);
assert.equal(partition.after_completed_original,213);
assert.equal(doc.specimen,323);
assert.equal(prior.length,597872);
assert.equal(sha(rulesRaw),'6f669655fce3f1935e41b97f2fd69005d4f44b7aad37e4c705a05d677fde8fc2');
function readPhysicalBank(){
  const spec=json('../../fixed-host-quotient.json'),N=2187,plus=new Uint16Array(N*N),opp=new Uint16Array(N),rep=new Uint16Array(N);
  for(let x=0;x<N;x++)for(let y=0;y<N;y++)plus[N*x+y]=(x%3+y%3)%3+3*plus[N*Math.floor(x/3)+Math.floor(y/3)];
  const add=(x,y)=>plus[N*x+y],sub=(x,y)=>add(x,opp[y]);
  for(let x=0;x<N;x++){opp[x]=add(x,x);rep[x]=Math.min(x,opp[x]);}
  const D=new Int16Array(N).fill(-1);D[1]=D[2]=0;
  for(const tri of spec.catalogue.specification){
    const points=tri.map((r,j)=>3*spec.catalogue.rows[r].reduce((m,v)=>3*m+v,0)+(spec.catalogue.phases[r]+Number(j===2))%3);
    const t=add(points[0],add(points[1],points[2]));
    for(const x of points)for(const y of points)if(x!==y)D[sub(x,y)]=t;
  }
  const bank=readFileSync(physicalBankPath,'utf8').trim().split('\n').map(line=>{
    const [support,id,...row]=line.trim().split(/\s+/).map(Number);assert.equal(row.length,26);
    return {support,id,cells:Array.from({length:13},(_,i)=>[row[2*i],row[2*i+1]])};
  });
  assert.equal(bank.length,k===1660?21128:22238);
  return {g:{N,rep,opp,add,sub,D},primary:spec.primary_tables[k===1660?0:1],bank};
}
const S=physicalBankPath?readPhysicalBank():compactPrimary(k),{N,rep,add,sub}=S.g;
const orbit=(d,t)=>t?Array.from(new Set([d,rep[add(d,t)],rep[sub(d,t)]])).sort((x,y)=>x-y):[d];
const key=(d,t)=>orbit(d,t)[0]*N+t;
const literalNames=new Map(),clauseSets=doc.records.map(row=>row.extra_signed_families.map(([d,t])=>key(d,t)));
for(const C of clauseSets)for(const cell of C)if(!literalNames.has(cell))literalNames.set(cell,literalNames.size);
const bits=clauseSets.map(C=>C.reduce((v,c)=>v|(1n<<BigInt(literalNames.get(c))),0n));
const bad=flags=>bits.some(q=>(q&flags)===q);
const imp=new Map(),memo=new Map();
for(const line of rulesRaw.toString().trim().split('\n'))if(line.startsWith('I ')){
  const [,a,b]=line.split(' ').map(Number);const x=key(Math.floor(a/N),a%N),y=key(Math.floor(b/N),b%N);
  if(!imp.has(x))imp.set(x,[]);imp.get(x).push(y);
}
function consequences(c){
  if(memo.has(c))return memo.get(c);
  let m=0n;const queue=[c],reached=new Set(queue);
  for(let i=0;i<queue.length;i++){
    const x=queue[i],index=literalNames.get(x);
    if(index!==undefined)m|=1n<<BigInt(index);
    for(const y of imp.get(x)??[])if(!reached.has(y)){queue.push(y);reached.add(y);}
  }
  memo.set(c,m);return m;
}
const maskOf=cells=>cells.reduce((m,[d,t])=>m|consequences(key(d,t)),0n);
const all=(1n<<BigInt(literalNames.size))-1n;
const fixed=S.primary.slice();
for(let d=1;d<N;d++)if(rep[d]===d&&S.g.D[d]>=0)fixed.push([d,S.g.D[d]]);
const base=maskOf(fixed),secondary=json('../../primary-'+k+'-native-35.json').cases;
const before=Array.from({length:36},()=>new Set()),after=Array.from({length:36},()=>new Set());
const bank=Array.from({length:36},()=>new Map());
for(const row of S.bank)bank[row.support].set(row.id,{...row,imp:maskOf(row.cells)});
const starting=json('./after-153/secondary-disjunction-'+k+'-190.json');
const sourceByCase=new Map(starting.sources.map(f=>[f.original,f]));
const worlds=[],failed=[];
for(const [index,id]of partition.primary_models.find(m=>m.primary===k).unclassified){
  const frozen=sourceByCase.get(index);assert.equal(frozen.native,id);
  assert.deepEqual(secondary[index].unconditioned_row,[19,id]);
  let options=bank.map(rows=>[...rows.keys()]);options[19]=[id];
  if(frozen.root_path){const raw=read(frozen.root_path);assert.equal(sha(raw),frozen.root_sha256);
    const r=JSON.parse(raw);assert.deepEqual([r.primary,r.original_case,...r.native],[k,index,19,id]);
    assert.equal(r.receipt.status,'bounded');options=r.receipt.remaining_all_options;}
  let current=options.map((ids,s)=>ids.map(v=>bank[s].get(v)).filter(Boolean));
  assert(current.every(opts=>opts.length));
  for(let s=0;s<36;s++)for(const row of current[s])before[s].add(row.id);
  let known=base|maskOf(secondary[index].cells);const originalCounts=current.map(x=>x.length),rounds=[];
  for(let step=0;;step++){
    assert(step<100);
    const next=current.map(opts=>opts.filter(r=>!bad(known|r.imp)));
    const empty=next.findIndex(opts=>!opts.length);
    const counts=next.map(x=>x.length);
    if(empty>=0||bad(known)){
      failed.push({index,id,empty,rounds,known:known.toString(16),counts});current=null;break;
    }
    for(let s=0;s<36;s++)assert(counts[s]<=current[s].length);
    let more=known;
    for(const opts of next)more|=opts.reduce((v,r)=>v&r.imp,all);
    if(more===known){current=next;break;}
    rounds.push({new_mask:(more^known).toString(16),counts});current=next;known=more;
  }
  if(!current)continue;
  for(let s=0;s<36;s++)for(const row of current[s])after[s].add(row.id);
  worlds.push({index,id,source:frozen.root_path??null,original_counts:originalCounts,rounds,counts:current.map(x=>x.length)});
}
const marked=json('../../fixed-host-quotient.json').catalogue;
const marks=marked.specification.map(tri=>{
  const x=tri.map((r,j)=>3*marked.rows[r].reduce((m,v)=>3*m+v,0)+(marked.phases[r]+Number(j===2))%3);
  const t=add(x[0],add(x[1],x[2])),d=rep[sub(x[0],x[1])];return [...orbit(d,t),rep[t]];
});
const present=after.map((ids,s)=>{const z=new Set();for(const id of ids)for(const [d,t]of bank[s].get(id).cells)z.add(d*N+t);return z;});
const native=new Uint8Array(prior.length),updated=prior.slice(),changes=[];
const has=(b,d,t)=>{const x=d*N+t;return (b[x>>>3]>>(x&7))&1;},set=(b,d,t)=>{const x=d*N+t;b[x>>>3]|=1<<(x&7);};
for(const cells of present)for(const x of cells)native[x>>>3]|=1<<(x&7);
if(worlds.length)for(let s=0;s<36;s++)for(const u of marks[s])for(let v=1;v<N;v++){
  if(rep[v]!==v||v===u)continue;
  const directions=[u,v,rep[add(u,v)],rep[sub(u,v)]];
  for(const hole of directions){const arms=directions.filter(a=>a!==hole).sort((a,b)=>a-b);
    for(const t of[hole,S.g.opp[hole]]){
      const fresh=arms.filter(d=>!has(updated,d,t)).length;
      if(!fresh||arms.some(d=>present[s].has(d*N+t)))continue;
      for(const d of arms)set(updated,d,t);
      changes.push([arms[0],t,s,fresh]);
    }
  }
}
const carry=Array.from({length:256},(_,b)=>b.toString(2).replaceAll('0','').length),count=b=>b.reduce((v,c)=>v+carry[c],0);
const lost=before.map((ids,s)=>[...ids].filter(i=>!after[s].has(i)).sort((a,b)=>a-b));
const focused=[[13,169],[13,170],[13,1538],[13,2905],[13,2906],[24,673],[24,674]].map(([s,i])=>[s,i,bank[s].has(i),before[s].has(i),after[s].has(i)]);
const result={specimen:323,condition:[1297,33],primary:k,partition_sha256:sha(partRaw),clauses_sha256:sha(clausesRaw),absolute_and_previous_sha256:sha(prior),rules_sha256:sha(rulesRaw),
  named_families:[...literalNames.keys()].map(x=>[Math.floor(x/N),x%N]),source_clause_count:bits.length,worlds,failed,
  native_options_before:before.map(q=>q.size),native_options_after:after.map(q=>q.size),newly_removed_by_support:lost,requested_native_crosswalk:focused,
  native_possible_cells:count(native),native_possible_sha256:sha(native),native_possible_zlib_base64:deflateSync(native,{level:9}).toString('base64'),
  added_cells:count(updated)-count(prior),signed_representatives_with_native_witness:changes,updated_sha256:sha(updated),updated_cells:count(updated)};
assert.equal(result.added_cells,changes.reduce((a,row)=>a+row[3],0));
writeFileSync(out,JSON.stringify(result)+'\n');
console.log(JSON.stringify({primary:k,worlds:worlds.length,failed:failed.length,lost:lost.reduce((v,a)=>v+a.length,0),native_cells:result.native_possible_cells,added:result.added_cells,focused,sha256:result.updated_sha256}));
