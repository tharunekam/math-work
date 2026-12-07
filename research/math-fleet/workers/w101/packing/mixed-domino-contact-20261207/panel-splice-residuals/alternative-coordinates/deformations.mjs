export function deformationModel(tiles,side) {
 const xs=[...new Set(tiles.flatMap(t=>[t[1],t[1]+t[3]]))].sort((a,b)=>a-b);
 const ys=[...new Set(tiles.flatMap(t=>[t[2],t[2]+t[4]]))].sort((a,b)=>a-b);
 if(xs[0]||ys[0]||xs.at(-1)!==side||ys.at(-1)!==side)throw Error('Exterior');
 const base=[...xs.slice(1),...ys.slice(1,-1)],n=tiles.length,d=base.length;
 const xi=z=>z===0?-1:xs.indexOf(z)-1;
 const yi=z=>z===0?-1:z===side?xs.length-2:xs.length-2+ys.indexOf(z);
 const endpoints=tiles.map(([k,x,y,w,h])=>[xi(x),xi(x+w),yi(y),yi(y+h)]);
 const a=endpoints.map(([l,r,b,t],i)=>{
  const row=new Float64Array(d+n);
  for(const [index,coef]of [[r,1],[l,-1],[t,-1],[b,1]])if(index>=0)row[index]+=coef;
  row[d+i]=1;return row;
 });
 const pivot=[],free=[];
 for(let j=0;j<d;j++){
  const i=pivot.length;let k=i;while(k<n&&Math.abs(a[k][j])<1e-9)k++;
  if(k===n){free.push(j);continue;}
  [a[i],a[k]]=[a[k],a[i]];
  const c=a[i][j];for(let q=0;q<d+n;q++)a[i][q]/=c;
  for(let r=0;r<n;r++)if(r!==i){const c=a[r][j];for(let q=0;q<d+n;q++)a[r][q]-=c*a[i][q];}
  pivot.push(j);
 }
 const signs=tiles.map(t=>t[3]-t[4]);
 return {n,d,xs,ys,base,endpoints,sideSlot:xs.length-2,pivot,free,
   rows:a.map(r=>Array.from(r)),signs};
}

export function searchFrames(model, gap, maxLabel=100, limit=2**model.n, patterns=null){
 const {n,d,base,endpoints,pivot,free,rows,signs,sideSlot}=model;
 if(free.length||pivot.length!==d)throw Error('This constructor requires a nonsingular square system');
 const delta=signs.map((s,i)=>Float64Array.from({length:d},(_,j)=>-2*s*rows[j][d+i]));
 const coords=Float64Array.from(base),v=new Int32Array(d),sigma=signs.slice();
 for(let j=0;j<d;j++)for(let i=0;i<n;i++) { const [,,b,e]=endpoints[i];coords[j]-=gap*rows[j][d+i]*((e===sideSlot?1:0)-(b===sideSlot?1:0)); }
 const results=new Map();let integral=0,physical=0,failed=0;
 let previous=0;
 const count=patterns?patterns.length:Math.min(limit,2**n);
 for(let t=0;t<count;t++){
   const word=patterns?patterns[t]:t^(t>>>1);
   let changed=word^previous;
   while(changed){const bit=changed&-changed,k=31-Math.clz32(bit),mul=sigma[k]===signs[k]?1:-1;
    sigma[k]=-sigma[k];for(let j=0;j<d;j++)coords[j]+=mul*delta[k][j];changed^=bit;}
   previous=word;
   const S=Math.round(coords[sideSlot]);const G=S-gap;if(S<2||G<2||S>512||G>512||(gap===0&&(S&1))||Math.abs(coords[sideSlot]-S)>2e-5)continue;
   let ok=true;
   for(let j=0;j<d;j++){v[j]=Math.round(coords[j]);if(Math.abs(v[j]-coords[j])>2e-5||v[j]<=0||v[j]>(j<=sideSlot?S:G)){ok=false;break;}}
   if(!ok)continue;
   for(let j=1;j<=sideSlot;j++)if(v[j]<=v[j-1]){ok=false;break;}
   if(!ok)continue;
   for(let j=sideSlot+2;j<d;j++)if(v[j]<=v[j-1]){ok=false;break;}
   if(!ok||(sideSlot+1<d&&v[d-1]>=G))continue;
   integral++;
   const labels=new Set(),tiles=[];let area=0,mask=0n;
   for (let ii=0;ii<endpoints.length;ii++){const [l,r,b,e]=endpoints[ii];
    const x=l<0?0:v[l],y=b<0?0:v[b],w=v[r]-x,h=(e===sideSlot?G:v[e])-y,k=Math.min(w,h);
    if(k<1||k>maxLabel||w-h!==sigma[ii]||labels.has(k)){ok=false;break;}
    labels.add(k);tiles.push([k,x,y,w,h]);area+=w*h;mask|=1n<<BigInt(k-1);
   }
   if(!ok||area!==S*G)continue;
   for(let i=0;i<n&&ok;i++)for(let j=0;j<i;j++){
    const [,a,b,w,h]=tiles[i],[,c,e,u,v]=tiles[j];
    if(a<c+u&&c<a+w&&b<e+v&&e<b+h){ok=false;break;}
   }
   if(!ok){failed++;continue;}
   physical++;
   const h=mask.toString(16);if(!results.has(h))results.set(h,[S,G,word,tiles]);
 }
 return {integral,physical,failed,results:[...results]};
}

