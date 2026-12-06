import fs from 'node:fs';
import {createHash} from 'node:crypto';

const yes=(v,msg)=>{if(!v)throw Error(msg)};
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const order=(a,b)=>{for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]<b[i]?-1:1;return 0};
const rowdot=(a,b)=>a.reduce((s,x,i)=>s+BigInt(x)*BigInt(b[i]),0n);
const gcd=(u,v)=>v===0n?(u<0n?-u:u):gcd(v,u%v);
const range=n=>Array.from({length:n},(_,i)=>i);
function verifyHull(poly,cells) {
 const R=poly.constraints,V=poly.vertices,D=poly.scale,n=10;
 yes(D===60&&R.length===24&&V.length===78,'geometry shape');
 let rays=range(n).map(i=>range(n).map(j=>BigInt(i===j)));const stages=[];
 for(let r=0;r<n;r++)yes(R[r].every((z,i)=>z===Number(r===i)),'coordinate halfspace');
 for(let s=n;s<R.length;s++){
  const vals=rays.map(x=>rowdot(R[s],x)),inc=rays.map(x=>R.slice(0,s).reduce((m,r,i)=>rowdot(r,x)===0n?m|(1n<<BigInt(i)):m,0n));
  const out=new Map();function add(p){out.set(p.join(','),p)}
  rays.forEach((p,i)=>{if(vals[i]>=0n)add(p)});
  for(let i=0;i<rays.length;i++)if(vals[i]>0n)for(let j=0;j<rays.length;j++)if(vals[j]<0n){
   const active=inc[i]&inc[j];if(inc.some((v,k)=>k!==i&&k!==j&&(v&active)===active))continue;
   const p=rays[i].map((x,k)=>vals[i]*rays[j][k]-vals[j]*x),d=p.reduce(gcd,0n);yes(d>0n,'new ray');add(p.map(x=>x/d));
  }
  rays=[...out.values()];stages.push(rays.length);
 }
 const vv=rays.map(r=>{const d=r.reduce((a,b)=>a+b,0n);yes(BigInt(D)%d===0n,'vertex denominator');return r.map(z=>Number(z*(BigInt(D)/d)))}).sort(order);
 yes(same(vv,V),'exact clipping disagreed');
 const masks=R.map(r=>V.reduce((m,v,i)=>rowdot(r,v)===0n?m|1n<<BigInt(i):m,0n)),cache=new Map();
 const bits=m=>range(V.length).filter(i=>(m>>BigInt(i)&1n)===1n);
 function faces(mask,dim){if(cache.has(mask))return cache.get(mask);const ids=bits(mask);
  if(ids.length===dim+1){const res=[ids];cache.set(mask,res);return res}
  const all=[...new Set(masks.map(k=>k&mask).filter(k=>k!==0n&&k!==mask))],fac=all.filter(f=>!all.some(g=>g!==f&&(g&f)===f));
  let apex=-1,score=-1;for(const i of ids){const d=fac.filter(g=>(g>>BigInt(i)&1n)===1n).length;if(d>score){score=d;apex=i}}
  const acc=[];for(const f of fac)if((f>>BigInt(apex)&1n)===0n)for(const sub of faces(f,dim-1))acc.push([...sub,apex].sort((a,b)=>a-b));cache.set(mask,acc);return acc;
 }
 const keys=faces((1n<<BigInt(V.length))-1n,9),M=new Map(keys.map(c=>[c.join(','),c]));const out=[...M.values()].sort(order);yes(same(out,cells),'face coning differed');
 return { clipping_stages:stages,vertices:V.length,coning_faces:cache.size,closed_simplices:out.length };
}
function det(mat){const v=mat.map(r=>r.map(BigInt));let prev=1n,sign=1n;for(let col=0;col<9;col++){let i=col;while(i<10&&v[i][col]===0n)i++;if(i===10)return 0n;if(i!==col){[v[col],v[i]]=[v[i],v[col]];sign=-sign}const d=v[col][col];for(let j=col+1;j<10;j++)for(let k=col+1;k<10;k++){const a=v[j][k]*d-v[j][col]*v[col][k];yes(a%prev===0n,'Bareiss division');v[j][k]=a/prev}prev=d}return sign*v[9][9]}
function verify(input,C){
 const {poly,tri,F,old,donors,accepted947,accepted968}=input,V=poly.vertices,cs=tri.simplices;
 const done=new Set(old.complete_ids);yes(done.size===906&&donors.length===36,'earlier baseline');
 const include=l=>{for(const r of l){yes(Number.isInteger(r)&&r>=0&&r<1006&&!done.has(r),'overlapping ledger '+r);done.add(r)}};
 include(donors.map(d=>{yes(d.complete&&d.unresolved_leaves===0&&d.unresolved_volume==='0','unresolved 942 founder');return d.root}));include(accepted947.added);yes(done.size===947,'947 count');
 const residual=()=>range(1006).filter(i=>!done.has(i));
 yes(same(residual(),Object.keys(accepted947.witnesses).map(Number).sort((a,b)=>a-b)),'947 inventory');
 include(accepted968.proper_leaf_cone_roots);include(accepted968.direct_newly_completed);yes(done.size===968&&accepted968.baseline_complete===947&&accepted968.total_computational_coverage===968,'968 count');
 yes(C.base_count===968&&C.base_commit==='e21876b8eb86563b0fdf494d8d01e5affdf5e98b'&&same(residual(),C.residual_roots)&&C.residual_roots.length===38,'frozen residual set');
 const geom=verifyHull(poly,cs),g=C.automorphism;yes(same(g,[1,0,3,2,5,4,7,6,8,9])&&g.every((x,i)=>g[x]===i),'automorphism');const vertex=new Set(V.map(v=>v.join(',')));
 for(const v of V)yes(vertex.has(g.map(j=>v[j]).join(',')),'vertex map');const E=poly.graphs.find(x=>x.key===poly.target).edges;
 for(const [i,j] of E)yes(E.some(([a,b])=>a===g[i]&&b===g[j]||a===g[j]&&b===g[i]),'edge map');
 yes(cs.length===1006&&F.length===1006&&V.every(v=>v.length===10&&v.reduce((a,b)=>a+b,0)===poly.scale),'dimensions');
 const determinants=[];let orientationProducts=0;for(const [b,c]of cs.entries()){const pts=c.map(k=>V[k]);const d=det(pts);yes(d!==0n,'source rank '+b);determinants.push(d<0n?-d:d);yes(F[b].length===10,'facets');for(let i=0;i<10;i++)for(let j=0;j<10;j++){const z=rowdot(F[b][i],pts[j]);yes(i===j?z>0n:z===0n,'oriented facets');orientationProducts++}}
 const ids=C.certificates.map(z=>z.root);yes(same(ids,[313,332,542,547,604,642,644])&&ids.every(r=>C.residual_roots.includes(r)),'claimed outputs');
 let restrictions=0,simple=0,comb=0,entries=0;for(const {root,cuts}of C.certificates){
  const P=cs[root].map(k=>g.map(j=>V[k][j]));yes(det(P)!==0n,'image rank');
  for(const rows of F)for(const row of rows){yes(P.some(v=>rowdot(row,v)!==0n),'whole image lies in a facet');restrictions++}
  yes(cuts.length===38,'residual rows');for(const [i,cut]of cuts.entries()){
   const terms=Array.isArray(cut)?cut:[[cut,'1']];if(terms.length===1)simple++;else comb++;
   yes(terms.length>0&&new Set(terms.map(a=>a[0])).size===terms.length,'cut supports');
   const row=Array(10).fill(0n);for(const [j,m]of terms){yes(Number.isInteger(j)&&j>=0&&j<10&&/^[1-9][0-9]*$/.test(m),'cut coefficient');for(let z=0;z<10;z++)row[z]+=BigInt(m)*BigInt(F[C.residual_roots[i]][j][z])}
   for(const v of P){yes(rowdot(row,v)<=0n,'positive exterior expression');entries++}
  }
 }
 return{base:968,residual:38,outputs:ids,conditional_coverage:975,...geom,determinants_nonzero:determinants.length,total_abs_determinant:String(determinants.reduce((a,b)=>a+b)),source_determinants:ids.map(i=>String(determinants[i])),oriented_products:orientationProducts,nonzero_facet_restrictions:restrictions,single_rows:simple,multirows:comb,transport_signs:entries};
}

const pins={
  "poly": [
    "../polytope.json",
    "147a8b576d5cbc480925b2a558ae83a712ed0213"
  ],
  "tri": [
    "../triangulation.json",
    "6d0564e4551d907108e911253a353e72c5e126cd"
  ],
  "F": [
    "../simplex-facet-forms.json",
    "a237ba689b65acecc41546db4054c552ceeaf428"
  ],
  "old": [
    "../complement-symmetry-906-receipt.json",
    "87a3b6c005edf1e2b56f2ac89340b9823e0426f6"
  ],
  "donors": [
    "../symmetry-947/new-donors.json",
    "31dceb761b2632ef76fefc1a1f98620a67d5ec7f"
  ],
  "accepted947": [
    "../symmetry-947/certificate.json",
    "cba5446b6e445ae3c72ac09f8dabbfb2d885b7d7"
  ],
  "accepted968": [
    "base-968.json",
    "4790a4d9f8d406e0fb91bd76ab8334e6a970ad8f"
  ]
};
function read(name,oid){const data=fs.readFileSync(new URL(name,import.meta.url));const digest=createHash('sha1').update('blob '+data.length+'\0').update(data).digest('hex');yes(digest===oid,'input identity '+name);return JSON.parse(data)}
const input=Object.fromEntries(Object.entries(pins).map(([key,[path,oid]])=>[key,read(path,oid)]));
const result=verify(input,read('cuts.json','267afd2b0d19a54333947740398bef1630fd67f4'));
yes(same(result,read('receipt.json','6b2c5bb054b3a2e4e81025e573f611956281f8cd')),'independent replay receipt');
console.log(JSON.stringify(result,null,2));
