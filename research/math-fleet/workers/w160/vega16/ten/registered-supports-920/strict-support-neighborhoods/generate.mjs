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

function faceCenters(tables,gh){const size=1<<16,K=16;const s=new Float64Array(size*K),cnt=new Int32Array(size);for(const data of tables)for(const row of data.trim().split('\n')){const v=row.split('|')[0].trim().split(/\s+/).map(Number);const m=v.reduce((t,x,i)=>x?t|(1<<i):t,0);cnt[m]++;for(let i=0;i<K;i++)s[K*m+i]+=v[i]}for(let k=0;k<K;k++)for(let m=0;m<size;m++)if(m&1<<k){const a=m^(1<<k);cnt[m]+=cnt[a];for(let i=0;i<K;i++)s[K*m+i]+=s[K*a+i]}const d=(a,b)=>b?d(b,a%b):a,centers=[];for(let m=1;m<size;m++){if(!cnt[m]||![[8,9],[11,12],[9,14],[12,15]].every(([i,j])=>(m>>i&1)||(m>>j&1)))continue;const w=Array.from(s.subarray(m*K,(m+1)*K));if(w.reduce((t,x,i)=>x?t|(1<<i):t,0)!==m)continue;const g=w.reduce(d);for(let i=0;i<16;i++)w[i]/=g;const T=w.reduce((s,x)=>s+x);if(2*w.slice(0,8).reduce((a,b)=>a+b)<=T||gh.maximal_independent_masks.some(I=>5*w.reduce((s,x,i)=>s+(I>>i&1)*x,0)>=2*T))continue;if(w[8]+w[10]+w[12]+w[15]>w[9]+w[11]+w[13]+w[14])throw Error('orientation');if(50*gh.edges.reduce((s,[i,j])=>s+w[i]*w[j],0)<=4*T*T)throw Error('density');centers.push({m,w,T,N:cnt[m]})}return centers}

function pairedMinimum(w,E){
 const ids=w.map((x,i)=>x>0?i:-1).filter(i=>i>=0),N=ids.length,L=1<<N,I=Object.fromEntries(ids.map((v,i)=>[v,i])),v=ids.map(i=>w[i]),n=Array(N).fill(0),T=v.reduce((a,b)=>a+b,0);
 for(const [a,b] of E)if(a in I&&b in I){n[I[a]]|=1<<I[b];n[I[b]]|=1<<I[a]}
 const wt=new Float64Array(L);for(let m=1;m<L;m++){const b=m&-m,i=31-Math.clz32(b);wt[m]=wt[m^b]+v[i]}
 let best=Infinity,half=null;
 for(let m=0;m<L;m++){const r=T-2*wt[m];if(r<0)continue;let q=0;for(let i=0;i<N;i++){const ni=n[i];q+=2*v[i]*wt[ni&(m&(1<<i)?m:L-1-m)]}
 for(let j=0;j<N;j++)if(!(m&1<<j)&&r<=2*v[j]){const work=q+2*r*(2*wt[n[j]&m]-wt[n[j]]);if(work<best){best=work;half=Array(w.length).fill(0);for(let i=0;i<N;i++)half[ids[i]]=(m&1<<i)?2*v[i]:j===i?r:0;}}
 }if(!Number.isSafeInteger(best))throw Error('integer range');return{q:best,h:half};
}

function generateBallPolicies(tables,graph){
 const centers=faceCenters(tables,graph),policies=[];
 for(const {m,w} of centers){
   const {h}=pairedMinimum(w,graph.edges);
   let filled=0,pivot=-1;
   for(let j=0;j<16;j++){
     if(w[j]>0 && h[j]===2*w[j])filled |= 1<<j;
     else if(h[j]>0){if(pivot!==-1)throw Error('non-extreme half');pivot=j;}
   }
   if(pivot===-1)pivot=w.findIndex((x,j)=>x>0 && !(filled>>j&1));
   policies.push([m,filled,pivot]);
 }
 return {description:'[support mask, saturated mask, pivot] at the primitive-sum center of each strict support face',policies};
}

console.log(JSON.stringify(generateBallPolicies(tables,graph)));
