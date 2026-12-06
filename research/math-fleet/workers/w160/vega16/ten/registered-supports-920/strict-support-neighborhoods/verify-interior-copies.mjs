import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

const pins={
  "graph-audit.json": "eb384a1ae87ce4721a600e9816cdd37e12a39421ebe28d33dd0849e94416af10",
  "vertices-00.txt": "5f05edf130013238a5d0413999407805fa0352d3403f47515336b61e64c8008e",
  "vertices-01.txt": "533eb0e865ecc4736468af8c4a627097fc3b28cb07f1ed68eb8559fc069ccb16",
  "vertices-02.txt": "abdb30b542a09f6c8c4219746784e926ba522543addca02b84bf4ba639733817",
  "vertices-03.txt": "bf6d1d49e6df7843c93dd4931b98b79eaa19dd8f93d404fcf15e2b2fda53a638",
  "vertices-04.txt": "3d46c94e6741dbc79e1341e197699b9a5e1670049acf8a310ca504decd490539",
  "vertices-05.txt": "f35dbe7ee408ce4c2694d23fbc9264c329d797fad91ed11a36ef4d3d96fa9b08",
  "vertices-06.txt": "f815e358c6bb3043481a112ddcc2d25451cd236cb0f95e24efa513e23a30b2aa",
  "vertices-07.txt": "949bc9a6fcfad8a7e3d358a3b6fb8d21c54890f64dc3fc81ecbde841bfafc802",
  "vertices-08.txt": "106c554034937494eecc1a708600698976af0b6d5b414c568c3294827edf77ba",
  "vertices-09.txt": "0a470b22601513c9510f3095c6f3bd701d198d7f59148d198cb2f3f3710aea8c",
  "two": "c739aab267483372f28a3db761d5b26b031dd560e226c2c9f3bf13e16bbdba7d"
};
function checked(key,path) {
  const data=readFileSync(new URL(path,import.meta.url));
  if(createHash('sha256').update(data).digest('hex') !== pins[key])throw Error('source digest '+path);
  return data.toString('utf8');
}
const tables=Array.from({length:10},(_,i)=>{
  const name='vertices-'+String(i).padStart(2,'0')+'.txt';
  return checked(name,'../../../capacity-polytope/'+name);
});
const graph=JSON.parse(checked('graph-audit.json','../../../graph-audit.json'));

function verifyInteriorCopies(tables,graph,patterns,policies){
 const data=tables.flatMap(txt=>txt.trim().split('\n').map(l=>{
   const w=l.split('|')[0].trim().split(/\s+/).map(Number);
   return {w,t:w.reduce((s,x)=>s+x),mask:w.reduce((s,x,j)=>x?s|(1<<j):s,0)};
 }));
 const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a, frac=(a,b)=>{const g=gcd(a,b);return String(a/g)+'/'+String(b/g)};
 let obligations=0,incidence=0,jobs=0,gcount=0;const min=new Map();
 for(const [mask,fill,pivot] of policies.policies){
   const vertices=data.filter(q=>(mask&q.mask)===q.mask);incidence+=vertices.length;
   const w=Array(16).fill(0);for(const v of vertices)for(let i=0;i<16;i++)w[i]+=v.w[i];
   const g=Number(w.map(BigInt).reduce(gcd));w.forEach((x,i)=>w[i]=x/g);const t=w.reduce((s,x)=>s+x);
   const h=w.map((x,i)=>fill>>i&1?2*x:0);h[pivot]=t-h.reduce((s,x)=>s+x);
   const k=w.map((x,i)=>2*x-h[i]);
   if(h.some((x,i)=>x<0||k[i]<0)||h.reduce((a,b)=>a+b)!==t)throw Error('center cut');
   const q=graph.edges.reduce((s,[i,j])=>s+h[i]*h[j]+k[i]*k[j],0);
   const ah=Array(16).fill(0),ak=Array(16).fill(0);for(const [i,j] of graph.edges){ah[i]+=h[j];ah[j]+=h[i];ak[i]+=k[j];ak[j]+=k[i]}
   const ord=Array.from({length:16},(_,i)=>i).sort((a,b)=>(ah[a]-ak[a])-(ah[b]-ak[b])||a-b);
   const bs=patterns.minimal_support_embeddings.filter(e=>(mask&e.mask)===e.mask);
   const special=bs.some(x=>x.images[1])&&!bs.some(x=>x.images[0]);if(special)gcount++;
   const parameters=[[1,13]];if(special)parameters.push([2,13]);if(mask===65535)parameters.push([3,25]);
   for(const v of vertices){
     let remaining=v.t,mixed=0;for(const i of ord){const cap=2*v.w[i],x=Math.min(remaining,cap);remaining-=x;mixed+=ah[i]*x+ak[i]*(cap-x);}
     if(remaining!==0||!Number.isSafeInteger(mixed)||!Number.isSafeInteger(q))throw Error('integer capacity/range');
     const V=BigInt(v.t),T=BigInt(t),Q=BigInt(q),M=BigInt(mixed);
     for(const [a0,b0] of parameters){
       const a=BigInt(a0),b=BigInt(b0),l=b-a;
       const slack=4n*b*b*T*T*V-25n*l*l*Q*V-25n*a*l*M*T-20n*a*a*T*T*V;
       const denominator=50n*b*b*T*T*V;
       if(slack<=0n)throw Error('insufficient slack at '+mask+':'+v.mask);
       const key=a0+'/'+b0,old=min.get(key);
       if(!old||slack*old[1]<old[0]*denominator)min.set(key,[slack,denominator,mask]);
       obligations++;
     }
   }jobs++;
 }
 if(jobs!==5794||gcount!==76||incidence!==1664964)throw Error('missing faces');
 return{centers:jobs,grotzsch_only_centers:gcount,original_vertices:data.length,center_face_vertex_pairs:incidence,
   exact_threshold_checks:obligations,scale_and_minimum_certified_slack:Object.fromEntries([...min].map(([k,[n,d,mask]])=>[k,{minimum_slack:frac(n,d),support:mask}]))};
}

const pattern=JSON.parse(checked('two','../all-induced-homomorphisms/two-patterns.json'));
const policy=readFileSync(new URL('./policies.json',import.meta.url));
if(createHash('sha256').update(policy).digest('hex')!=='d6262a05031a8e8c4ad36b8b6e0775b07d56f81d9bcdb34af886f5a3b1d27002')throw Error('policy digest');
console.log(JSON.stringify(verifyInteriorCopies(tables,graph,pattern,JSON.parse(policy)),null,2));
