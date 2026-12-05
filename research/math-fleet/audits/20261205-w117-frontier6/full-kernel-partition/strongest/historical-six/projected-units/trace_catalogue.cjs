'use strict';
const {readFileSync,writeFileSync}=require('node:fs'),{gunzipSync}=require('node:zlib'),{createHash}=require('node:crypto'),{join}=require('node:path');
function closures(original,additional,cubes) {
 const rows=[...original,...additional],OFFSET=278,ws=Array.from({length:557},()=>[]),idx=[],vals=new Int8Array(279),trail=[];let head=0;
 function value(l){return (l<0?-1:1)*vals[Math.abs(l)]}
 function put(l){const q=value(l);if(q)return q>0;trail.push(l);vals[Math.abs(l)]=l<0?-1:1;return true}
 function reset(m){while(trail.length>m)vals[Math.abs(trail.pop())]=0;head=m}
 for(let i=0;i<rows.length;i++){const r=rows[i];idx.push([0,1]);if(r.length===1){if(!put(r[0]))throw Error('base clash')}else{ws[OFFSET+r[0]].push(i);ws[OFFSET+r[1]].push(i)}}
 function bcp(){while(head<trail.length){const l=-trail[head++],watchers=ws[l+OFFSET];let j=0;
 while(j<watchers.length){const id=watchers[j],c=rows[id],w=idx[id],wi=c[w[0]]===l?0:1;
 if(c[w[wi]]!==l)throw Error('broken watch');const other=w[wi^1],o=c[other];if(value(o)>0){j++;continue}
 let move=-1;for(let t=0;t<c.length;t++){if(t!==other&&value(c[t])>=0){move=t;break}}
 if(move>=0){w[wi]=move;watchers[j]=watchers[watchers.length-1];watchers.pop();ws[OFFSET+c[move]].push(id)}
 else{if(!put(o))return id+1;j++}}}return 0}
if(bcp())throw Error('global root already conflicts');const start=trail.length,answer=[];for(const g of cubes){let ok=true;for(const v of g)if(!put(v))ok=false;const conflict=ok?bcp():-1;answer.push(conflict===0?trail.slice().sort((a,b)=>Math.abs(a)-Math.abs(b)):null);reset(start)}return answer}

const sha=b=>createHash('sha256').update(b).digest('hex');
const assert=(s,m='invalid source')=>{if(!s)throw Error(m)};
function rows(path){let b=readFileSync(path);if(path.endsWith('.gz'))b=gunzipSync(b);const lines=b.toString('ascii').trim().split(/\n/).map(s=>s.trim()).filter(x=>x&&!x.startsWith('c'));const hdr=lines.shift().split(/\s+/);assert(hdr[0]==='p'&&hdr[1]==='cnf'&&Number(hdr[2])===278&&Number(hdr[3])===lines.length,path);return {rows:lines.map(s=>{const a=s.split(/\s+/).map(Number);assert(a.pop()===0&&a.every(l=>l&&Math.abs(l)<=278));return a}),bytes:b.length,sha256:sha(b)}}
const [d,root,ap44,archive7036,affine5275,output]=process.argv.slice(2);
const original=rows(join(root,'input/inputs/formula.cnf')),prior=rows(join(d,'3829-base.cnf')),eleven=rows(join(d,'../first-five-plus.cnf')),affine=rows(affine5275),ap=rows(ap44),combined=rows(archive7036);
assert(original.sha256==='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'&&original.rows.length===21602);
assert(prior.rows.length===3829&&eleven.rows.length===11&&affine.rows.length===5275&&combined.rows.length===7036&&ap.rows.length===44);
assert(ap.sha256==='771168008527c12893c7b71b8481bfe7f1e48400afadda3b99dbb5d2a2377d4e');
const small=JSON.parse(readFileSync(join(d,'seventeen-global-rup.json')));assert(small.steps.length===1118);
const g=JSON.parse(readFileSync(join(d,'../w117-canonical-guard-order.json')));assert(g.length===2191);
const key=c=>c.slice().sort((a,b)=>a-b).join(',');
const unique=cc=>[...new Map(cc.map(c=>[key(c),c])).values()];
const old=[[...eleven.rows,[-191,-198,-217,-234,-249],[-187,-202,-219,-238,-245]]].flat();
const basis=unique([...prior.rows,...old,...small.steps.map(s=>s[0])]);
const a=closures(original.rows,basis,g);assert(a.filter(v=>v===null).length===559);
const eight=[-262,-249,-230,-166,-191,-204,-205,-170],ak=new Set(affine.rows.map(key));assert(combined.rows.some(r=>key(r)===key(eight)));
const cat=combined.rows.filter(c=>!ak.has(key(c))&&key(c)!==key(eight));assert(cat.length===1760);
const established=unique([...basis,...affine.rows,eight]);const prefix=JSON.parse(readFileSync(join(d,'../shared-25-prefix/entire-25-prefix.json')));established.push(prefix.guard.map(x=>-x));
const originalClosures=closures(original.rows,established,g),all=closures(original.rows,[...established,...cat],g);
const requests=[];for(let i=0;i<g.length;i++)if(originalClosures[i]){if(!all[i])requests.push({i,type:'exclude',guard:g[i]});else for(const l of all[i])if(!originalClosures[i].includes(l))requests.push({i,type:'implies',literal:l,guard:[...g[i],-l]});}
const base=[...original.rows,...established],db=[...base,...cat],occ=Array.from({length:557},()=>[]),units=[];
for(let i=0;i<db.length;i++){for(const l of db[i])occ[l+278].push(i);if(db[i].length===1)units.push([db[i][0],i]);}
function explain(guard){const a=new Int8Array(279),reason=new Int32Array(279).fill(-2),q=[];let head=0,conf=-1;
 function put(l,r){const v=Math.abs(l),s=Math.sign(l);if(a[v]===0){a[v]=s;reason[v]=r;q.push(l)}else if(a[v]!==s)conf=r;}
 for(const l of guard){assert(!a[Math.abs(l)]);put(l,-1)}for(const [l,i] of units){put(l,i);if(conf>=0)break;}
 while(conf<0&&head<q.length){const l=q[head++];for(const i of occ[-l+278]){let k=0,last=0,sat=false;for(const x of db[i]){const v=a[Math.abs(x)]*Math.sign(x);if(v===1){sat=true;break}if(!v){k++;last=x;}}if(sat||k>1)continue;if(!k){conf=i;break}put(last,i);if(conf>=0)break;}}
 assert(conf>=0);const seen=new Set(),leaf=new Set(),hs=[];
 function visit(i,s){if(seen.has(i))return;seen.add(i);for(const l of db[i])if(l!==s){assert(a[Math.abs(l)]*Math.sign(l)===-1);const r=reason[Math.abs(l)];if(r<0){assert(r===-1);leaf.add(-l)}else visit(r,-l)}hs.push(i+1)}
 visit(conf,0);const goal=[...leaf].map(v=>-v),f=new Set(goal);for(let i=0;i<hs.length;i++){let c=db[hs[i]-1];assert(c.every(l=>!f.has(-l)));const free=c.filter(l=>!f.has(l));if(!free.length){assert(i+1===hs.length);break}assert(free.length===1&&i+1<hs.length);f.add(-free[0])}
 return {global_observed_goal:goal,positive_hints:hs,catalogue_ordinals:hs.filter(z=>z>base.length).map(z=>z-base.length)};
}
const result=[];for(const req of requests){const r=explain(req.guard);const candidates=[...new Set(r.catalogue_ordinals)];assert(candidates.length);let retained=candidates.slice();for(const o of candidates){const smaller=retained.filter(j=>j!==o);if(closures(original.rows,[...established,...smaller.map(j=>cat[j-1])],[req.guard])[0]===null)retained=smaller}
 assert(closures(original.rows,[...established,...retained.map(j=>cat[j-1])],[req.guard])[0]===null);
 result.push({...req,...r,inclusion_minimal_within_first_trace:retained,remaining_original_catalogue_rows:retained.map(j=>cat[j-1])});
}
const ords=[...new Set(result.flatMap(z=>z.inclusion_minimal_within_first_trace))].sort((a,b)=>a-b);writeFileSync(output,JSON.stringify({formula:original.sha256,prior_base_3829:prior.rows?.length??3829,catalogue_count:cat.length,catalogue_sorted_git_source:combined.sha256,verified_scope_basis:established.length,initial:originalClosures.filter(x=>!x).length,after_catalogue:all.filter(x=>!x).length,actual_ordinary_or_conditional:true,unproved_rows_must_be_bound_before_interpreting_final_count:true,unique_catalogue_support:ords.map(j=>({id:j,row:cat[j-1]})),records:result},null,2)+'\n');console.log(JSON.stringify({prior:originalClosures.filter(x=>!x).length,after:all.filter(x=>!x).length,records:result.length,individual_support:result.map(z=>[z.i,z.type,z.inclusion_minimal_within_first_trace]),unique_support:ords.length}));
