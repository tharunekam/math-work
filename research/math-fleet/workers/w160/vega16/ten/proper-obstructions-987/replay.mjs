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

const git=b=>createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex');
function checked(file,oid){const b=readFileSync(new URL(file,import.meta.url));if(git(b)!==oid)throw Error('source '+file);return JSON.parse(b)}
const pins=checked('tree-inputs.json','f4670b7b768840cd1bb57497aae08dce3104c269'),trees={};
for(const [i,p]of Object.entries(pins)){if(!p.path){if(i!=='289')throw Error('unbound tree');continue}
 const relative=i==='148'?'../../../verification/half-support-24/progress/root-148.json':'../hosted-regions/root-'+i+'.json';let b;
 try{b=readFileSync(new URL(relative,import.meta.url))}catch{}
 if(!b||git(b)!==p.git_blob)b=execFileSync('git',['show',p.ref+':'+p.path],{cwd:fileURLToPath(new URL('.',import.meta.url)),maxBuffer:4194304});
 if(git(b)!==p.git_blob||b.length!==p.bytes||createHash('sha256').update(b).digest('hex')!==p.sha256)throw Error('proper tree '+i);trees[i]=JSON.parse(b)[i];}
const J=checked('../joint-987/joint.json','48b8caf44240125e410a55d335fc03fc3f6edea5');
const result=checkProper(checked('../polytope.json','147a8b576d5cbc480925b2a558ae83a712ed0213'),checked('../triangulation.json','6d0564e4551d907108e911253a353e72c5e126cd'),checked('../simplex-facet-forms.json','a237ba689b65acecc41546db4054c552ceeaf428'),checked('../symmetry-cover.json','c2b2e41b0fa9129d574473b3a656ee2cac879ec6').automorphisms,J.residual,checked('points.json','b1519d062131adcdd9b638d833b6bfbc4a9b33f2'),trees);
if(JSON.stringify(result)!==JSON.stringify(checked('receipt.json','6870090817ed749753ebb6e55c041ce1a4bc1812')))throw Error('incorrect receipt');
console.log(JSON.stringify(result,null,2));
