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

function verifyAmbientCopies(tables,graph,patterns,policies) {
  const vertices=tables.flatMap(table=>table.trim().split('\n').map(line=>{
    const w=line.split('|')[0].trim().split(/\s+/).map(Number);
    return {w,mass:w.reduce((a,b)=>a+b),mask:w.reduce((m,x,i)=>x?(m|(1<<i)):m,0)};
  }));
  const add=(a,b)=>a+b, gcd=(a,b)=>b?gcd(b,a%b):a, gcdBig=(a,b)=>b?gcdBig(b,a%b):a;
  const minima=new Map();
  const accept=(name,m,top,bottom)=>{
    if(top<=0n)throw Error('nonpositive margin for '+m+' at '+name);
    const old=minima.get(name);
    if(!old||top*old[1]<old[0]*bottom)minima.set(name,[top,bottom,m]);
  };
  let simple=0, special=0, separate=0, comparisons=0;
  for(const [mask,filled,pivot] of policies.policies){
    const w=Array(16).fill(0);
    for(const z of vertices)if((z.mask&mask)===z.mask)for(let i=0;i<16;i++)w[i]+=z.w[i];
    const scale=w.reduce(gcd);w.forEach((v,i)=>w[i]=v/scale);
    const t=w.reduce(add),h=w.map((v,i)=>(filled>>i&1)?2*v:0);
    h[pivot]=t-h.reduce(add);const k=w.map((v,i)=>2*v-h[i]);
    if(h.reduce(add)!==t||k.reduce(add)!==t||h.some((v,i)=>v<0||k[i]<0))throw Error('center half');
    const ah=Array(16).fill(0),ak=Array(16).fill(0);let q=0;
    for(const [a,b] of graph.edges){
      ah[a]+=h[b];ah[b]+=h[a];ak[a]+=k[b];ak[b]+=k[a];q+=h[a]*h[b]+k[a]*k[b];
    }
    if(!Number.isSafeInteger(q))throw Error('center numerator');
    const T=BigInt(t),Q=BigInt(q);
    const oneTwentieth=4n*400n*T*T-25n*361n*Q-20n*19n*T*T-10n*T*T;
    const denom=50n*400n*T*T;
    if(oneTwentieth>0n){simple++;accept('1/20',mask,oneTwentieth,denom);}
    const forbidden=patterns.minimal_support_embeddings.filter(a=>(mask&a.mask)===a.mask);
    const isSpecial=forbidden.some(a=>a.images[1])&&!forbidden.some(a=>a.images[0]);
    if(isSpecial)special++;
    if(oneTwentieth>0n&&!isSpecial)continue;
    const order=Array.from({length:16},(_,i)=>i).sort((a,b)=>ah[a]-ak[a]-ah[b]+ak[b]||a-b);
    let numerator=0,denominator=1;
    for(const z of vertices){
      let need=z.mass,a=0;
      for(const j of order){const cap=2*z.w[j],u=Math.min(cap,need);need-=u;a+=ah[j]*u+ak[j]*(cap-u);}
      if(need||!Number.isSafeInteger(a*denominator)||!Number.isSafeInteger(numerator*z.mass))throw Error('integer range');
      if(a*denominator>numerator*z.mass){numerator=a;denominator=z.mass;}comparisons++;
    }
    const M=BigInt(numerator),V=BigInt(denominator);
    const compare=(a,b,name)=>{
      const l=b-a;
      accept(name,mask,4n*b*b*T*T*V-25n*l*l*Q*V-25n*a*l*M*T-20n*a*a*T*T*V,50n*b*b*T*T*V);
    };
    if(oneTwentieth<=0n){separate++;compare(1n,20n,'1/20');}
    if(isSpecial)compare(3n,25n,'3/25');
  }
  if(vertices.length!==19688||simple+separate!==5794||special!==76)throw Error('coverage');
  return {source_vertices:vertices.length,all_centers:simple+separate,symmetric_endpoint_proofs:simple,
    greedy_endpoint_proofs:separate,grotzsch_only_centers:special,greedy_face_vertex_comparisons:comparisons,
    scales:Object.fromEntries([...minima].map(([key,[a,b,m]])=>{const g=gcdBig(a,b);return [key,{minimum_proof_margin:String(a/g)+'/'+String(b/g),support:m}]}))};
}

const pattern=JSON.parse(checked('two','../all-induced-homomorphisms/two-patterns.json'));
const policy=readFileSync(new URL('./policies.json',import.meta.url));
if(createHash('sha256').update(policy).digest('hex')!=='d6262a05031a8e8c4ad36b8b6e0775b07d56f81d9bcdb34af886f5a3b1d27002')throw Error('policy digest');
console.log(JSON.stringify(verifyAmbientCopies(tables,graph,pattern,JSON.parse(policy)),null,2));
