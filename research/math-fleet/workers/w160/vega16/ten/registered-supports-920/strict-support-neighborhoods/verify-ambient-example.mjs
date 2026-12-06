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

function checkExample(tables,graph,policy,packet) {
 const vertices=tables.flatMap(s=>s.trim().split('\n').map(l=>l.split('|')[0].trim().split(/\s+/).map(Number)));
 if(vertices.flat().some(x=>!Number.isInteger(x)||x<0)||vertices.reduce((b,v)=>v.reduce((a,x)=>a+x,b),0)>0xffffffff)throw Error('finite accumulator range');
 const size=1<<16, totals=Array.from({length:16},()=>new Uint32Array(size));
 for(const y of vertices){
   const mask=y.reduce((m,x,i)=>x?m|1<<i:m,0);
   for(let j=0;j<16;j++)totals[j][mask]+=y[j];
 }
 for(const arr of totals)for(let bit=1;bit<size;bit*=2)
   for(let mask=0;mask<size;mask++)if(mask&bit)arr[mask]+=arr[mask^bit];
 const c=packet.source_center_mask,center=totals.map(ar=>BigInt(ar[c])),sum=w=>w.reduce((a,b)=>a+b,0n);
 const w=packet.weight.map(BigInt),t=sum(w),v=packet.endpoint_primitive.map(BigInt),tv=sum(v),tc=sum(center),h=packet.first_half.map(BigInt),comp=w.map((x,i)=>x-h[i]);
 if(!vertices.some(z=>z.every((y,i)=>BigInt(y)===v[i])))throw Error('endpoint');
 for(let i=0;i<16;i++)if(25n*w[i]*tc*tv!==22n*center[i]*t*tv+3n*v[i]*t*tc)throw Error('homothety');
 if(w.some(x=>x<=0n)||h.some((x,i)=>x<0n||comp[i]<0n)||2n*sum(h)!==t||t!==15000n)throw Error('half');
 const sat=h.reduce((m,x,i)=>x===w[i]?m|(1<<i):m,0),pivots=h.map((x,i)=>x>0n&&x<w[i]?i:-1).filter(i=>i>=0);
 if(sat!==7120||pivots.join()!=='0'||2n*sum(w.slice(0,8))<=t)throw Error('mask/pivot/core');
 const cost=z=>2n*graph.edges.reduce((s,[i,j])=>s+z[i]*z[j],0n),q=cost(h)+cost(comp);
 if(q!==14944610n||25n*q>=2n*t*t||25n*cost(w)<=4n*t*t)throw Error('cost');
 const maxIndependent=graph.maximal_independent_masks.reduce((best,m)=>{const z=sum(w.filter((x,i)=>m>>i&1));return z>best?z:best},0n);
 if(maxIndependent!==5633n||5n*maxIndependent>=2n*t)throw Error('independence');
 const crown=w[9]+w[11]+w[13]+w[14]-w[8]-w[10]-w[12]-w[15];
 if(crown<=0n)throw Error('orientation');
 let equality=0;
 for(const [mask] of policy.policies){
   const a=totals.map(ar=>BigInt(ar[mask])),d=sum(a);let delta=0n;
   for(let j=0;j<16;j++){const u=w[j]*d-a[j]*t;delta+=u<0n?-u:u;}
   const left=110000n*delta,right=9909n*2n*t*d;
   if(left<right)throw Error('closer center '+mask);
   if(left===right){equality++;if(mask!==48971)throw Error('unexpected tie');}
 }
 if(equality!==1||policy.policies.length!==5794)throw Error('nearest');
 return {full_support:65535,center:c,mass:Number(t),half_mass:Number(sum(h)),saturated_mask:sat,pivot:pivots[0],
  core_mass:Number(sum(w.slice(0,8))),maximum_independent_mass:Number(maxIndependent),crown_orientation_margin:Number(crown),
  paired_ordered_cost:Number(q),original_ordered_cost:Number(cost(w)),energy_denominator:Number(t*t),
  exact_distances_checked:policy.policies.length,minimum_total_variation:'9909/110000'};
}

const policy=readFileSync(new URL('./policies.json',import.meta.url));
if(createHash('sha256').update(policy).digest('hex')!=='d6262a05031a8e8c4ad36b8b6e0775b07d56f81d9bcdb34af886f5a3b1d27002')throw Error('policy digest');
const packet={
  "source_center_mask": 48971,
  "endpoint_primitive": [
    0,
    0,
    1,
    0,
    1,
    1,
    0,
    2,
    0,
    1,
    0,
    0,
    1,
    1,
    1,
    1
  ],
  "weight": [
    1254,
    1254,
    180,
    2080,
    180,
    180,
    2080,
    360,
    1089,
    1168,
    591,
    1561,
    771,
    1168,
    180,
    904
  ],
  "first_half": [
    291,
    0,
    0,
    0,
    180,
    0,
    2080,
    360,
    1089,
    1168,
    0,
    1561,
    771,
    0,
    0,
    0
  ]
};
console.log(JSON.stringify(checkExample(tables,graph,JSON.parse(policy),packet),null,2));
