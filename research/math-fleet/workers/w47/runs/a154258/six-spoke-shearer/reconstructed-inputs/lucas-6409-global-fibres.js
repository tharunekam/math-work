function makePairSides(p,D){
 const T=2*D,F=[0n,1n];
 for(let k=2;k<=T+1;k++)F.push((F[k-1]+F[k-2])%p);
 if(F[T]!==0n||F[T+1]!==1n)throw Error("period");
 function rows(vals){const m=new Map();for(const [k,v] of vals){if(m.has(v))m.get(v).w++;else m.set(v,{v,k,w:1});}
 return [...m.values()].sort((x,y)=>x.v<y.v?-1:x.v>y.v?1:0);}
 let I=Array.from({length:D},(_,j)=>j);
 return {a:rows(I.map(j=>[2*j,F[2*j]])),bs:[0,1].map(t=>rows(I.map(j=>[2*j+t,F[2*j+t]**2n%p])))};
}
function exactFibres(modulus,D){
 const p=BigInt(modulus),{a,bs}=makePairSides(p,D),W=4294967296,K=2048,mask=BigInt(W-1);
 const part=x=>[Number(x&mask),Number(x>>32n&mask)];
 const [plo,phi]=part(p);
 function profile(b){
  let histogram=new Map(),winner=null,top=0,distinct=0,total=0,match=0;
  function emit(ij,w){histogram.set(w,(histogram.get(w)||0)+1);distinct++;total+=w;
   if(w>top){const i=Math.floor(ij/b.length),j=ij%b.length,v=(a[i].v+b[j].v)%p;top=w;winner={i:a[i].k,t:b[j].k,residue:v.toString()};}}
  if(p<10000000n){
   const cnt=new Uint32Array(Number(p)),first=new Int32Array(Number(p)).fill(-1);
   const bv=b.map(x=>Number(x.v));
   for(let i=0;i<a.length;i++){let av=Number(a[i].v);for(let j=0;j<b.length;j++){
    let v=av+bv[j];if(v>=cnt.length)v-=cnt.length;if(first[v]===-1)first[v]=i*b.length+j;cnt[v]+=a[i].w*b[j].w;}}
   for(let v=0;v<cnt.length;v++)if(cnt[v])emit(first[v],cnt[v]);
  }else{
   const n=b.length,base=2**Math.ceil(Math.log2(a.length*n+1)),xs=a.map(x=>part(x.v)),ys=b.map(x=>part(x.v));
   const cuts=a.map(x=>{let l=0,h=n;const v=p-x.v;while(l<h){let m=(l+h)>>>1;if(b[m].v<v)l=m+1;else h=m;}return l;});
   const bins=Array.from({length:K},()=>[]);ys.forEach(([lo],j)=>bins[lo&(K-1)].push(j));
   for(let h=0;h<K;h++){
    const table=new Map();
    for(let i=0;i<a.length;i++){const [xl,xh]=xs[i],cut=cuts[i];
     for(let c=0;c<=1;c++){const list=bins[(h-xl+c*plo)&(K-1)];
      for(const j of list){if(c===0?j>=cut:j<cut)continue;
       const [yl,yh]=ys[j],lo=xl+yl-c*plo,hi=(xh+yh-c*phi+Math.floor(lo/W))>>>0;
       const key=hi*2097152+((lo>>>0)>>>11),old=table.get(key),w=a[i].w*b[j].w,idx=i*n+j;
       if(old===undefined)table.set(key,base*w+idx);
       else{const first=old%base,oi=Math.floor(first/n),oj=first%n;
        if(a[oi].v+b[oj].v-(oj<cuts[oi]?0n:p)!==a[i].v+b[j].v-(c?p:0n))throw Error("unequal residues share a fingerprint; use full-key fallback");
        table.set(key,old+base*w);match++;}
      }
     }
    }
    for(const v of table.values())emit(v%base,Math.floor(v/base));
   }
  }
  if(total!==D*D)throw Error("lost pairs");
  const target=BigInt(winner.residue),lookup=new Map(b.map(z=>[z.v,z.w]));let exact=0;
  for(const x of a)exact+=x.w*(lookup.get((target-x.v+p)%p)||0);
  if(exact!==top)throw Error("witness disagreement");
  return {ordered_pairs:total,ordinary_values:a.length,squared_values:b.length,distinct,occupancy_counts:Object.fromEntries([...histogram].sort((l,r)=>l[0]-r[0])),maximum:top,extremizer:winner,full_residue_fingerprint_matches:match};
 }
 return {modulus:String(p),order:D,profiles:bs.map(profile)};
}
if(typeof module!=="undefined")module.exports={exactFibres};
