import {readFileSync} from 'node:fs';
import {execFileSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
import {createHash} from 'node:crypto';

function checkProper(poly,tri,F,group,ids,P,T){const yes=(x,msg)=>{if(!x)throw Error(msg)},dot=(x,y)=>x.reduce((s,z,i)=>s+BigInt(z)*BigInt(y[i]),0n),gcd=(a,b)=>b?gcd(b,a%b):a,edges=[],visits={strict_root_facets:0,strict_midpoint_decisions:0,strict_proper_leaves:0,unpartitioned_root_visits:0};for(const [key,o]of Object.entries(P)){
 const root=o.id,roots=[root,...o.key.split(',').map(Number)];yes(roots.length===4&&roots.every(r=>ids.includes(r)),'root occupancy');const support=[...new Set(roots)].sort((u,v)=>u-v);yes(support.join(',')===key,'incidence support');edges.push(support);
 yes(o.w.length===10&&o.w.every(x=>Number.isSafeInteger(x)&&x>0),'barycentric positivity');const points=tri.simplices[root].map(i=>poly.vertices[i]),x=Array.from({length:10},(_,j)=>points.reduce((s,v,i)=>s+BigInt(o.w[i])*BigInt(v[j]),0n));
 for(const [a,r]of roots.entries()){const y=group[a].map(j=>x[j]),V=tri.simplices[r].map(i=>poly.vertices[i]),D=F[r].map((row,i)=>dot(row,V[i])),lcm=D.reduce((s,z)=>s/gcd(s,z)*z,1n),w=F[r].map((row,i)=>lcm/D[i]*dot(row,y));yes(w.every(z=>z>0n),'not in root interior');visits.strict_root_facets+=10;let t=T[r],path='';
 if(!t){yes(r===289&&o.paths[a]==='','unbound proper tree');visits.unpartitioned_root_visits++;continue}
 while(t.children){yes(t.children.length===2&&Array.isArray(t.edge)&&t.edge.length===2,'split format');const [i,j]=t.edge;yes(Number.isInteger(i)&&Number.isInteger(j)&&0<=i&&i<j&&j<10,'split indices');const v=w[i]-w[j];yes(v!==0n,'point lies on midpoint boundary');visits.strict_midpoint_decisions++;if(v>0n){w[i]=v;w[j]*=2n;path+='0';t=t.children[0]}else{w[j]=-v;w[i]*=2n;path+='1';t=t.children[1]}}
 yes(!t.policies&&(!t.children)&&(t.pending===true||Array.isArray(t.edge)&&typeof t.gap==='number')&&path===o.paths[a],'terminal is not the claimed open proper leaf');visits.strict_proper_leaves++}}
 const bases=[],limit=1<<ids.length;let searched=0;for(let k=0;k<=ids.length&&!bases.length;k++){function gen(start,left,chosen){if(!left){searched++;if(edges.every(e=>e.some(n=>chosen.includes(n))))bases.push(chosen);return}for(let i=start;i+left<=ids.length;i++)gen(i+1,left-1,[...chosen,ids[i]])}gen(0,k,[])}
 return{base:987,residual_roots:ids.length,explicit_points:edges.length,graph_images:edges.length*4,...visits,forced_lower_bound:bases[0].length,minimum_hitting_sets:bases,subsets_tested:searched};
}

function checkTwoRemovals(P,T,F,G,joint,positive,negative,trees){const assert=(x,why)=>{if(!x)throw Error(why)},dot=(a,b)=>a.reduce((s,x,i)=>s+BigInt(x)*BigInt(b[i]),0n),gcd=(a,b)=>b===0n?(a<0n?-a:a):gcd(b,a%b),key=ids=>[...new Set(ids)].sort((a,b)=>a-b).join(','),perm=new Set(),good=new Set(Object.keys(positive)),known=new Set(),seen=new Set(),out={positive_subtrees:0,farkas_cuts:0,proved_cut_coordinates:0,binary_splits:0};for(let u=0;u<4;u++)for(let v=0;v<4;v++)assert(G[u].every((x,k)=>G[v][x]===G[u^v][k]),'group position');
 const cmap=new Map();function isPos(t){if(!t)return false;if(cmap.has(t))return cmap.get(t);const v=t.policies?true:t.children?isPos(t.children[0])&&isPos(t.children[1]):false;cmap.set(t,v);return v}
 for(const o of negative){const labels=[o.root,...o.key.split(',').map(Number)],PV=T.simplices[o.root].map(i=>P.vertices[i]);assert(joint.table[o.root][o.key].w,'global tuple');for(let z=0;z<4;z++)perm.add(labels.map((_,i)=>labels[i^z]).join(','));seen.add(key(labels));const state=labels.map((root,a)=>{const f=F[root],op=T.simplices[root].map(i=>P.vertices[i]),d=f.map((r,j)=>dot(r,op[j])),m=d.reduce((u,y)=>u/gcd(u,y)*y,1n);const P2=PV.map(x=>G[a].map(k=>x[k]));return{t:trees[root],rows:f.map((r,i)=>P2.map(x=>dot(r,x)*(m/d[i])))}});function verify(node,st){if(node==='p'){assert(st.some(s=>isPos(s.t)),'closed branch without positive coverage');out.positive_subtrees++;return}
  if(node.c){const A=st.flatMap(x=>x.rows.map(r=>{const g=r.reduce(gcd,0n);return g>1n?r.map(v=>v/g):r}));assert(node.c.length>0&&node.c.every(([i,n])=>Number.isInteger(i)&&i>=0&&i<40&&/^[1-9][0-9]*$/.test(n)),'cut format');for(let j=0;j<10;j++){assert(node.c.reduce((s,[i,v])=>s+BigInt(v)*A[i][j],0n)<=0n,'separating cut sign');out.proved_cut_coordinates++}out.farkas_cuts++;return}
  const a=node.b;assert(Number.isInteger(a)&&a>=0&&a<4&&node.s.length===2&&st[a].t?.children,'invalid split');const t=st[a].t,[i,j]=t.edge,R=st[a].rows,delta=R[i].map((u,k)=>u-R[j][k]);for(const z of [0,1]){const v=st.slice(),s=R.slice();if(z===0){s[i]=delta;s[j]=R[j].map(w=>2n*w)}else{s[j]=delta.map(w=>-w);s[i]=R[i].map(w=>2n*w)}v[a]={t:t.children[z],rows:s};verify(node.s[z],v)}out.binary_splits++}
 verify(o.proof,state)}
 let orderedRemoved=0;for(const [i,opts]of Object.entries(joint.table))for(const [k,x]of Object.entries(opts))if(x.w){const labels=[+i,...k.split(',').map(Number)],h=key(labels);known.add(h);if(!good.has(h)){assert(perm.has(labels.join(',')),'missing unresolved family');orderedRemoved++}}
 assert(good.size+seen.size===known.size&&[...good].every(h=>known.has(h)&&!seen.has(h)),'incomplete or overlapping families');return{whole_root_label_sets:known.size,proper_witness_label_sets:good.size,impossible_sets:[...seen],ordered_tuples_removed:orderedRemoved,...out}}

const git=b=>createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex');
function checked(file,oid){const b=readFileSync(new URL(file,import.meta.url));if(git(b)!==oid)throw Error('source '+file);return JSON.parse(b)}
const pins=checked('tree-inputs.json','dcea0596ba36b72976460a60bbe85ef74506597d'),trees={};
for(const [i,p]of Object.entries(pins)){if(!p.path){if(i!=='289')throw Error('unbound tree');continue}
 const relative=i==='148'?'../../../verification/half-support-24/progress/root-148.json':'../hosted-regions/root-'+i+'.json';let b;
 try{b=readFileSync(new URL(relative,import.meta.url))}catch{}
 if(!b||git(b)!==p.git_blob)b=execFileSync('git',['show',p.ref+':'+p.path],{cwd:fileURLToPath(new URL('.',import.meta.url)),maxBuffer:4194304});
 if(git(b)!==p.git_blob||b.length!==p.bytes||createHash('sha256').update(b).digest('hex')!==p.sha256)throw Error('proper tree '+i);trees[i]=JSON.parse(b)[i];}
const J=checked('../joint-987/joint.json','48b8caf44240125e410a55d335fc03fc3f6edea5');
const P=checked('../polytope.json','147a8b576d5cbc480925b2a558ae83a712ed0213'), T=checked('../triangulation.json','6d0564e4551d907108e911253a353e72c5e126cd'), F=checked('../simplex-facet-forms.json','a237ba689b65acecc41546db4054c552ceeaf428'), G=checked('../symmetry-cover.json','c2b2e41b0fa9129d574473b3a656ee2cac879ec6').automorphisms;
const witnesses=checked('points.json','5ba8d468323e1182ca29477ca571ad33a9569c1a'),excluded=checked('excluded.json','f0c3b95732ebef6267049112a6847f8eaf3590dd');
const result={positive:checkProper(P,T,F,G,J.residual,witnesses,trees),negative:checkTwoRemovals(P,T,F,G,J,witnesses,excluded,trees)};
if(JSON.stringify(result)!==JSON.stringify(checked('receipt.json','116440f739fd21a8f50f494d11861920e689e939')))throw Error('incorrect receipt');
console.log(JSON.stringify(result,null,2));
