import assert from 'node:assert/strict';
import {folder,read,inputData} from './inputs.mjs';

export function allTemplateTables(){
 const n=27,add=(a,b)=>a||b?((a+b)%3)+3*add(a/3|0,b/3|0):0,neg=x=>add(x,x),sub=(a,b)=>add(a,neg(b)),rep=x=>Math.min(x,neg(x)),dirs=Array.from({length:26},(_,i)=>i+1).filter(x=>rep(x)===x);
 const arms=(d,t)=>[...new Set([d,rep(add(d,t)),rep(sub(d,t))])].sort((a,b)=>a-b),longs=[];
 for(const t of dirs)for(const d of dirs){if(d===t)continue;const a=arms(d,t);if(a[0]===d)longs.push({axes:a,hole:t});}
 if(longs.length!==52)throw Error('projective triples');
 const map=new Map();for(const a of dirs)for(const b of dirs)if(a<b){const x=[...new Set([a,b,rep(add(a,b)),rep(sub(a,b))])].sort((a,b)=>a-b);map.set(x.join('.'),x);}
 const proj=[...map.values()],result=[];let geometry=0;
 const addition=Array.from({length:n},(_,x)=>Array.from({length:n},(_,y)=>add(x,y))),difference=Array.from({length:n},(_,x)=>Array.from({length:n},(_,y)=>rep(sub(x,y)))),negation=Array.from({length:n},(_,i)=>neg(i));
 const objects=[];
 for(let i=0;i<longs.length;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){
  const all=[longs[i],longs[j],longs[k]],used=new Set(all.flatMap(o=>o.axes));if(used.size!==9)continue;
  if(proj.some(p=>all.every(t=>t.axes.every(x=>p.includes(x))||t.axes.every(x=>!p.includes(x)))))continue;geometry++;
  for(let s=0;s<8;s++){
   const D=Array(27).fill(-1);for(const d of dirs)D[d]=0;all.forEach((o,k)=>{for(const d of o.axes)D[d]=s&(1<<k)?neg(o.hole):o.hole;});
   const third=Array.from({length:n},(_,x)=>Array.from({length:n},(_,y)=>x===y?x:addition[D[difference[x][y]]][negation[addition[x][y]]]));
   for(let x=0;x<n;x++)for(let y=x+1;y<n;y++)if(third[x][y]===x||third[x][y]===y||third[x][third[x][y]]!==y)throw Error('not a Steiner system');
   let fine=true;const marks=new Int32Array(n);let stamp=0;
   for(let y=2;y<n&&fine;y++)for(let x=1;x<y&&fine;x++){
    if(third[x][y]===0)continue;stamp++;const queue=[0,x,y];marks[0]=marks[x]=marks[y]=stamp;
    for(let a=1;a<queue.length;a++)for(let b=0;b<a;b++){const z=third[queue[a]][queue[b]];if(marks[z]!==stamp){marks[z]=stamp;queue.push(z);}}
    if(queue.length!==27)fine=false;
   }
   if(fine){const entry=dirs.map(d=>D[d]);result.push(entry);}
  }
 }
 if(geometry!==468)throw Error('projective enumeration');
 return {dirs,partitions_without_closed_vector_2plane:geometry,all_signed_first_tests:8*geometry,balanced:result};
}

export function throughDirectionGeometry(spec, nonvector){
 const n=2187,A=new Int16Array(n*n),neg=new Int16Array(n),rep=new Int16Array(n);
 for(let i=0;i<n;i++)for(let j=0;j<n;j++)A[i*n+j]=3*A[(i/3|0)*n+(j/3|0)]+(i+j)%3;
 const add=(i,j)=>A[i*n+j];for(let i=0;i<n;i++){neg[i]=add(i,i);rep[i]=Math.min(i,neg[i]);}
 const sub=(i,j)=>add(i,neg[j]),line=(u,v)=>[rep[u],rep[v],rep[add(u,v)],rep[sub(u,v)]].sort((a,b)=>a-b),lineId=(u,v)=>{const p=line(u,v);return n*p[0]+p[1];};
 const initial=new Map([[1,0]]),nativeSupports=[],nativeSet=new Set(),cat=spec.catalogue,enc=x=>x.reduce((a,b)=>3*a+b,0);
 for(const [i,j,k]of cat.specification){const p=[[i,0],[j,0],[k,1]].map(([v,w])=>enc(cat.rows[v].concat((cat.phases[v]+w)%3))),t=p.reduce(add,0),used=new Set([rep[t]]);
  for(const x of p)for(const y of p)if(x!==y){const d=rep[sub(x,y)];if(initial.has(d)&&initial.get(d)!==t)throw Error('bad catalogue');initial.set(d,t);used.add(d);}
  if(used.size!==4)throw Error('not a native long orbit');const u=[...used].sort((a,b)=>a-b),id=n*u[0]+u[1];if(nativeSet.has(id))throw Error('two native orbits per span');nativeSet.add(id);nativeSupports.push(u);
 }
 const one=new Map(),two=new Map();
 function demand(M,d,s){if(M.has(d)&&M.get(d)!==s)M.set(d,-2);else M.set(d,s);}
 for(const [_,points]of nonvector){for(let i=2;i<points.length;i++)for(let j=1;j<i;j++)for(let k=0;k<j;k++){
  const a=points[i],b=points[j],c=points[k],u=rep[sub(a,b)],v=rep[sub(a,c)],w=rep[sub(b,c)],s=add(a,add(b,c));
  if(u===v){if(s!==0)throw Error('wrong affine triple');demand(one,u,s);continue;}
  const key=lineId(u,v);if(!two.has(key))two.set(key,new Map());const M=two.get(key);for(const d of [u,v,w])demand(M,d,s);
 }}
 const spaces=[];for(let u=1;u<729;u++)if(u===rep[u])for(let v=u+1;v<729;v++)if(v===rep[v]){const q=line(u,v);if(q[0]===u&&q[1]===v)spaces.push([3*u,3*v]);}
 if(spaces.length!==11011||initial.size!==109)throw Error('incorrect projective census');
 const localDirs=Array.from({length:26},(_,i)=>i+1).filter(x=>rep[x]===x),lineMap=new Map();
 for(const u of localDirs)for(const v of localDirs)if(u<v){const g=line(u,v);lineMap.set(g.join('.'),g);}
 const localLines=[...lineMap.values()];return{n,add,sub,rep,neg,one,two,initial,nativeSupports,spaces,localDirs,localLines,lineId};
}

export function scanThrough41(G, templates, spec, mask, remaining, begin, end, filterForSpace=null, onAccept=null){
 const {n,add,rep,neg,one,two,initial,nativeSupports,spaces,localDirs,localLines,lineId}=G,ns=new Set(spec.certified_nonshort),live=new Set(remaining),stats={},counts={},survived={},examples={};
 for(const [d,s]of initial)if(s){ns.add(d);ns.add(rep[s]);}
 for(let d=1;d<n;d++)if(rep[d]===d){const k=d*n;if(mask[k>>3]&(1<<(k%8)))ns.add(d);}
 const addStat=k=>stats[k]=(stats[k]||0)+1,axisIndex=Array(27).fill(-1);localDirs.forEach((v,i)=>axisIndex[v]=i);
 for(let ix=begin;ix<end;ix++){
  const [u,v]=spaces[ix],basis=[41,u,v],V=new Int16Array(27),local=new Int16Array(n).fill(-1);
  for(let i=0;i<27;i++){let q=i,z=0;for(let a=0;a<3;a++){const digit=q%3;q=q/3|0;if(digit)z=add(z,digit===1?basis[a]:neg[basis[a]]);}V[i]=z;local[z]=i;}
  const dirs=localDirs.map(i=>rep[V[i]]),inside=new Set(dirs);
  let prescriptive=0,nativeImpossible=false;for(const q of nativeSupports){const k=q.reduce((a,d)=>a+Number(inside.has(d)),0);if(k===4)prescriptive++;else if(k){nativeImpossible=true;break;}}
  if(nativeImpossible){addStat('cuts_native_long_support');continue;}
  const required=new Int16Array(13).fill(-1);let conflict=false;
  function impose(d,s){if(s<0||local[s]<0){conflict=true;return;}
   const a=dirs.indexOf(d);if(a<0)throw Error('inapplicable subspace obligation');
   if(required[a]>=0&&required[a]!==s){conflict=true;return;}required[a]=s;
  }
  for(const d of dirs){if(initial.has(d))impose(d,initial.get(d));if(one.has(d))impose(d,one.get(d));}
  for(const L of localLines){const m=two.get(lineId(V[L[0]],V[L[1]]));if(m)for(const [d,s]of m)impose(d,s);}
  if(conflict){addStat('cuts_required_nonvector_intersections');continue;}
  let legal=new Uint8Array(13*27),prio=[];
  for(let a=0;a<13;a++){const d=dirs[a],req=required[a];let c=0;for(let t=0;t<27;t++){const s=V[t],k=d*n+s;
   if((req>=0&&s!==req)||(a===0&&!live.has(s))||(!s&&ns.has(d))||(mask[k>>3]&(1<<(k%8))))continue;legal[a*27+t]=1;c++;}
   prio.push([c,a]);}
  prio.sort((a,b)=>a[0]-b[0]);if(!prio[0][0]){addStat('cuts_empty_signed_cell');continue;}
  const acceptTemplate=filterForSpace?.(ix,basis);
  const per=new Map();for(let i=0;i<templates.length;i++){
   const T=templates[i];if(!T[0])continue;let okay=true;
   for(const [_,a]of prio)if(!legal[a*27+T[a]]){okay=false;break;}if(!okay||(acceptTemplate&&!acceptTemplate(T)))continue;
   const t=V[T[0]];if(onAccept)onAccept(ix,i,t);counts[t]=(counts[t]||0)+1;per.set(t,(per.get(t)||0)+1);
   if(examples[t]===undefined)examples[t]={space:ix,basis,template:i,table:dirs.map((d,j)=>[d,V[T[j]]])};
  }
  if(!per.size){addStat('cuts_all_balanced_local_tables');continue;}
  addStat(prescriptive?'remains_with_native_support':'remains_without_native_support');
  for(const [t,k]of per){if(!survived[t])survived[t]=[];survived[t].push([ix,k]);}
 }
 return {begin,end,stats,counts,positive_spaces:survived,examples};
}

export function verifyThrough41(){
 const {spec,nonvector,mask,remaining}=inputData(),expect=read(folder+'/through-vector-spaces.json');
 const templates=allTemplateTables(),geometry=throughDirectionGeometry(spec,nonvector),sum=scanThrough41(geometry,templates.balanced,spec,mask,remaining,0,11011);
 assert.deepEqual(sum.stats,expect.status_by_host);assert.deepEqual(sum.counts,expect.per_sum_models);
 assert.deepEqual(sum.positive_spaces,expect.per_sum_space_multiplicities);assert.deepEqual(sum.examples,expect.first_placement_for_each_sum);
 assert.equal(remaining.length,684);assert.equal(Object.keys(sum.counts).length,684);
 assert.equal(templates.partitions_without_closed_vector_2plane,468);assert.equal(templates.balanced.length,3744);
 const count=Object.values(sum.counts).reduce((a,b)=>a+b,0);assert.equal(count,1266806);
 console.log(JSON.stringify({spaces:geometry.spaces.length,valid_spaces:sum.stats.remains_without_native_support,templates:templates.balanced.length,signed_models:count}));
}
if(process.argv[1]?.endsWith('/verify-through-vector-spaces.mjs'))verifyThrough41();
