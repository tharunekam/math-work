function framePower(p,e){
 const n=p**e,mod=x=>(x%n+n)%n,dirs=[];
 for(let a=0;a<n;a++)for(let b=0;b<n;b++)for(let c=0;c<n;c++){const u=[a,b,c].find(v=>v%p!==0);if(u===1)dirs.push([a,b,c]);}
 const size=p**(2*e-2)*(p*p+p+1);if(size!==dirs.length)throw Error('direction cardinality');
 let tested=0,pairs=0;
 for(let a=0;a<n;a++)for(let b=0;b<n;b++)for(let c=0;c<n;c++)for(let d=0;d<n;d++){
   if(mod(a*d-b*c)!==1)continue;
   let v=0;while(v<e&&b%(p**(v+1))===0&&c%(p**(v+1))===0&&(a-d)%(p**(v+1))===0)++v;
   const actual=dirs.filter(([i,j,k])=>mod(b*j-c*i)===0&&mod(i*(a-d)+b*k)===0&&mod(j*(d-a)-c*k)===0).length;
   if(actual!==(v===e?size:p**(2*v)))throw Error('collision at '+[p,e,a,b,c,d]);
   ++tested;pairs+=actual;
 }
 return {p,e,directions:size,signedRelativeMatrices:tested,incidences:pairs};
}
function exteriorFrame(p,source,mode='bilateral'){
 const mod=x=>(x%p+p)%p,pack=(a,b,c,d)=>((a*p+b)*p+c)*p+d;
 const unpack=k=>{const d=k%p;k=(k-d)/p;const c=k%p;k=(k-c)/p;const b=k%p;return [(k-b)/p,b,c,d]};
 const mul=(g,h)=>[mod(g[0]*h[0]+g[1]*h[2]),mod(g[0]*h[1]+g[1]*h[3]),mod(g[2]*h[0]+g[3]*h[2]),mod(g[2]*h[1]+g[3]*h[3])];
 const power=(g,n)=>{let h=[1,0,0,1];while(n){if(n%2)h=mul(h,g);g=mul(g,g);n=Math.floor(n/2);}return h};
 const id=[1,0,0,1], marks=[[0,p-1,1,0],[0,1,p-1,0],[1,1,0,1],[1,p-1,0,1]];
 // These physical endpoints are a reference oracle. Individual measurements below
 // store only counts on left subgroup cosets; endpoint lists are never passed to the decoder.
 const arrivals=[];
 for(const x of source){arrivals.push(x);for(const s of marks){arrivals.push(mul(x,s));if(mode==='bilateral')arrivals.push(mul(s,x));}}
 const truth=new Map();for(const g of arrivals){const k=pack(...g);truth.set(k,(truth.get(k)??0)+1);}
 const qr=new Int32Array(p).fill(-1);for(let i=0;i<p;++i)qr[mod(i*i)]=i;
 const target=(p%4===1)?-1:1,order=(p-target)/2,inv2=(p+1)/2;
 const flags=[];
 select: for(let j=0;j<p;++j)for(let k=0;k<p;++k){const delta=mod(k*k+4*j);if(!delta||(qr[delta]===-1?-1:1)!==target)continue;flags.push([1,j,k]);if(flags.length===16)break select;}
 let candidates=null,steps=[];
 for(let at=0;at<Math.min(16,flags.length);at++){
   const [i,j,k]=flags[at],delta=mod(k*k+4*i*j),H=[];
   for(let y=0;y<p;++y){const root=qr[mod(4+delta*y*y)];if(root<0)continue;
     for(const z of new Set([root,mod(-root)])){const x=mod((z-y*k)*inv2),h=[x,mod(i*y),mod(j*y),mod(x+y*k)];
       if(pack(...power(h,order))===pack(...id))H.push(h);}
   }
   if(H.length!==order)throw Error('odd torus size');
   const minKey=(subgroup,g)=>{let best=Infinity;for(const h of subgroup){const k=pack(...mul(h,g));if(k<best)best=k;}return best;};
   const measure=subgroup=>{const out=new Map();for(const g of source){const k=minKey(subgroup,g);out.set(k,(out.get(k)??0)+1);}return out;};
   const one=measure(H),measurement=new Map(one);
   const bump=(k,w)=>measurement.set(k,(measurement.get(k)??0)+w);
   for(const s of marks){
     for(const [c,w] of one)bump(minKey(H,mul(unpack(c),s)),w);
     if(mode==='bilateral'){
       const si=[s[3],mod(-s[1]),mod(-s[2]),s[0]],conjugate=H.map(h=>mul(si,mul(h,s)));
       for(const [c,w] of measure(conjugate))bump(minKey(H,mul(s,unpack(c))),w);
     }
   }
   // Decode this projection. Expanding a single coset never exceeds (p+1)/2 entries.
   const list=new Map();for(const [id,weight] of measurement){const h=unpack(id);for(const a of H)list.set(pack(...mul(a,h)),weight);}
   if(candidates===null){candidates=list;}else{for(const [id,w] of candidates){if(!list.has(id))candidates.delete(id);else candidates.set(id,Math.min(w,list.get(id)));}}
   let upper=0;for(const w of candidates.values())upper+=w;
   steps.push({directions:at+1,possible:candidates.size,upperArrivalMass:upper});
   if(upper===arrivals.length)break;
 }
 let upper=0;for(const w of candidates.values())upper+=w;
 if(upper===arrivals.length){if(candidates.size!==truth.size||[...truth].some(([k,v])=>candidates.get(k)!==v))throw Error('incorrect exact certificate');}
 return {p,mode,source:source.length,arrivalMass:arrivals.length,physicalClosedSize:truth.size,physicalExterior:truth.size-source.length,
  exactByTotal:upper===arrivals.length,steps};
}
function trueLevels(p){const n=p,mod=x=>(x%n+n)%n,pack=g=>g.reduce((s,x)=>s*n+x,0),arr=[[1,0,0,1]],ds=[0],seen=new Set([pack(arr[0])]),ls=[];
 for(let i=0;i<arr.length;i++){const g=arr[i],[a,b,c,d]=g,h=ds[i];(ls[h]??=[]).push(g);for(const x of [[b,mod(-a),d,mod(-c)],[mod(-b),a,mod(-d),c],[a,mod(a+b),c,mod(c+d)],[a,mod(b-a),c,mod(d-c)]]){const k=pack(x);if(!seen.has(k)){seen.add(k);arr.push(x);ds.push(h+1);}}}
 return ls;
}

const term1511=[[0,55,989,0],[0,352,1335,0],[0,1159,176,0],[0,1456,522,0],[176,176,1335,176],[176,1335,176,176],[522,467,522,522],[522,1044,989,522],[989,467,522,989],[989,1044,989,989],[1335,176,1335,1335],[1335,1335,176,1335]];
const fields=[[2,1],[2,2],[2,3],[3,1],[3,2],[5,1],[7,1]].map(([p,e])=>framePower(p,e));
const controls=[5,7,11,13,17,19,23,29].map(p=>{const l=trueLevels(p);return {radius:l.length-1,preceding:l.at(-2).length,...exteriorFrame(p,l.at(-1))};});
console.log(JSON.stringify({fields,controls,large:exteriorFrame(1511,term1511)},null,2));
