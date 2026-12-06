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

function verifyBalls(tables,graph,pattern,certificate){
 const require=(x,msg)=>{if(!x)throw Error(msg);}, total=v=>v.reduce((a,b)=>a+b,0n), weighted=(r,m)=>r.reduce((s,x,i)=>s+((m>>i)&1?x:0n),0n);
 const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
 const ratio=(a,b)=>{const g=gcd(a,b);return `${a/g}/${b/g}`;};
 const n=16,all=65535,edges=graph.edges,adj=Array(n).fill(0);
 for(const [a,b] of edges){require(a!==b&&!(adj[a]&(1<<b)),"loop or repeated edge");adj[a]|=1<<b;adj[b]|=1<<a;}
 for(const [a,b] of edges)require((adj[a]&adj[b])===0,"graph must be triangle-free");
 const independent=[],maximal=[];
 for(let m=0;m<=all;m++){if(edges.every(([a,b])=>!((m>>a&1)&&(m>>b&1))))independent.push(m);}
 const ind=new Set(independent);for(const m of independent)if(Array.from({length:n},(_,j)=>j).every(j=>(m>>j&1)||!ind.has(m|1<<j)))maximal.push(m);
 require(maximal.join()===graph.maximal_independent_masks.slice().sort((a,b)=>a-b).join(),'maximal independent sets');
 const V=[],unique=new Set(),sums=new Map();
 for(const table of tables)for(const line of table.trim().split('\n')){
   const w=line.split('|')[0].trim().split(/\s+/).map(BigInt),t=total(w);
   require(w.length===16&&w.every(x=>x>=0n)&&t>0n&&w.reduce(gcd)===1n,"primitive vertex");
   require(!unique.has(w.join()),"duplicate vertex");unique.add(w.join());const mask=w.reduce((s,x,i)=>x?s|1<<i:s,0);V.push([w,t]);
   // Scatter this original vertex to every support face which contains it.
   const free=all^mask;
   for(let sub=free;;sub=(sub-1)&free){
     const key=sub|mask;if(!sums.has(key))sums.set(key,Array(n).fill(0n));
     const out=sums.get(key);for(let j=0;j<n;j++)out[j]+=w[j];
     if(sub===0)break;
   }
 }
 require(V.length===19688,"original mesh vertex count");
 const cases=new Map(),faces=certificate.policies;for(const [m,f,p] of faces){require(!cases.has(m),"repeated row");cases.set(m,[f,p]);}
 const order={},special=[],gp=pattern.minimal_support_embeddings;
 let valid=0,rmin=null,smin=null,frontier=null,orient=0,maskFull=null;
 for(let m=1;m<=all;m++){
   const point=sums.get(m);if(!point)continue;
   const d=point.reduce(gcd),w=point.map(v=>v/d),t=total(w);
   const supp=w.reduce((s,v,i)=>v?s|1<<i:s,0);
   const strict=supp===m&&[[8,9],[11,12],[9,14],[12,15]].every(([i,j])=>w[i]+w[j]>0n)
      &&2n*weighted(w,255)>t&&maximal.every(I=>5n*weighted(w,I)<2n*t);
   require(strict===cases.has(m),"strict-support census at "+m);
   if(!strict)continue;
   const e=2n*edges.reduce((s,[i,j])=>s+w[i]*w[j],0n);
   require(25n*e>4n*t*t,"registered density");
   const crown=w[9]+w[11]+w[13]+w[14]-w[8]-w[10]-w[12]-w[15];
   require(crown>=0n,"registered orientation");if(crown>0n)orient++;
   const [filled,pivot]=cases.get(m);
   require(Number.isInteger(pivot)&&pivot>=0&&pivot<n&&!(filled&1<<pivot)&&((filled&m)===filled)&&(m>>pivot&1),"invalid extreme indices");
   const h=w.map((x,i)=>(filled>>i&1)?2n*x:0n);h[pivot]=t-total(h);
   require(total(h)===t&&h.every((x,i)=>x>=0n&&x<=2n*w[i]),"half capacities");
   const k=w.map((v,i)=>2n*v-h[i]);require(total(k)===t,"complement");
   const q=edges.reduce((s,[i,j])=>s+h[i]*h[j]+k[i]*k[j],0n);
   const delta=4n*t*t-25n*q,den=50n*t*t;
   require(146n*delta>den&&5n*117n*delta>4n*den,"ordinary radii");
   if(!rmin||delta*rmin[1]<rmin[0]*den)rmin=[delta,den,m];
   const typ=gp.filter(x=>(x.mask&m)===x.mask);
   if(typ.some(v=>v.images[1])&&!typ.some(v=>v.images[0])){
     require(61n*delta>den&&5n*49n*delta>4n*den,"Grotzsch-only radii");
     if(!smin||delta*smin[1]<smin[0]*den)smin=[delta,den,m];
     special.push([w,t,m]);
   }
   if(m===65535)maskFull={weight:w.map(Number),denominator:Number(t),saturated:filled,pivot,paired_slack:ratio(delta,den)};
   const size=w.filter(x=>x).length;order[size]=(order[size]||0)+1;valid++;
 }
 require(valid===5794&&special.length===76&&valid===cases.size,"support count");
 // Compare all 76 distinguished centers directly with every prior polytope vertex.
 const abs=x=>x<0n?-x:x;let distanceChecks=0;
 for(const [w,t,m] of special)for(const [v,z] of V){
   const num=w.reduce((s,x,i)=>s+abs(x*z-v[i]*t),0n),den=2n*t*z;
   require(100n*num>13n*den,"distance to previous vertex");
   if(!frontier||num*frontier[1]<frontier[0]*den)frontier=[num,den,m];distanceChecks++;
 }
 return{original_vertices:V.length,source_edges:edges.length,independent_sets:independent.length,maximal_independent_sets:maximal.length,
   strict_supports:valid,strict_orientation_centers:orient,by_cardinality:order,grotzsch_only:special.length,
   minimum_center_slack:ratio(rmin[0],rmin[1]),grotzsch_center_slack:ratio(smin[0],smin[1]),
   total_variation_radii:{all:'1/146',all_independent_capped:'1/117',grotzsch_only:'1/61',grotzsch_only_independent_capped:'1/49'},
   distances_exhausted:distanceChecks,grotzsch_minimum_distance_to_previous_vertices:ratio(frontier[0],frontier[1]),full_support_example:maskFull};
}

const pattern=JSON.parse(checked('two','../all-induced-homomorphisms/two-patterns.json'));
const policy=readFileSync(new URL('./policies.json',import.meta.url));
if(createHash('sha256').update(policy).digest('hex')!=='d6262a05031a8e8c4ad36b8b6e0775b07d56f81d9bcdb34af886f5a3b1d27002')throw Error('policy digest');
console.log(JSON.stringify(verifyBalls(tables,graph,pattern,JSON.parse(policy)),null,2));
