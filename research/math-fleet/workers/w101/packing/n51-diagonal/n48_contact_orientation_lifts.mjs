// Complete orientation-vector search on the contact graph of a known side-140 dissection.
// Each candidate layout must independently cover all 19,600 cells before it enters the catalogue.
import {readFileSync} from 'node:fs';

function contactMatrix(tiles,mode="segment"){
 const n=tiles.length,side=140,verts=[],edges=[];
 for(let axis=0;axis<2;axis++){
   const p=axis?2:1,w=axis?4:3,q=axis?1:2,h=axis?3:4;
   const parent=Array.from({length:2*n},(_,i)=>i);
   function root(i){while(parent[i]!==i){parent[i]=parent[parent[i]];i=parent[i];}return i;}
   function join(i,j){parent[root(i)]=root(j);}
   const pos=[];for(const r of tiles)pos.push(r[p],r[p]+r[w]);
   for(let i=0;i<2*n;i++)for(let j=0;j<i;j++)if(pos[i]===pos[j]){
     const a=tiles[i>>1],b=tiles[j>>1];
     if(mode==="level"||pos[i]===0||pos[i]===side||((i^j)&1)&&Math.max(a[q],b[q])<Math.min(a[q]+a[h],b[q]+b[h]))join(i,j);
   }
   const ids=new Map();const indices=pos.map((v,i)=>{if(!v||v===side)return -1;const z=root(i);if(!ids.has(z)){ids.set(z,verts.length);verts.push([axis,v]);}return ids.get(z);});
   edges.push(indices);
 }
 const D=tiles.map((r,i)=>{const out=Array(verts.length).fill(0);for(const [c,j] of [[-1,edges[0][2*i]],[1,edges[0][2*i+1]],[1,edges[1][2*i]],[-1,edges[1][2*i+1]]])if(j>=0)out[j]+=c;return out;});
 return {D,verts,edges};
}

function modularSystem(data,tiles){
 const prime=1000003,signs=tiles.map(r=>2*(r[4]-r[3])),n=tiles.length,m=data.verts.length;
 const mod=x=>(x%prime+prime)%prime;
 function inverse(x){let a=x,t=1,e=prime-2;for(;e;e>>=1){if(e&1)t=t*a%prime;a=a*a%prime;}return t;}
 let rows=data.D.map((r,i)=>[...r,...tiles.map((_,j)=>i===j?signs[j]:0)]);
 let rank=0;for(let j=0;j<m;j++){
   const p=rows.findIndex((r,i)=>i>=rank&&r[j]);if(p<0)continue;
   [rows[p],rows[rank]]=[rows[rank],rows[p]];const pivot=rows[rank],a=inverse(mod(pivot[j]));
   for(let k=j;k<m+n;k++)pivot[k]=mod(pivot[k]*a);
   for(let i=0;i<n;i++)if(i!==rank&&rows[i][j]){const v=rows[i][j];for(let k=j;k<m+n;k++)rows[i][k]=mod(rows[i][k]-v*pivot[k]);}
   rank++;
 }
 return {prime,rank,m,n,coeff:rows.map(r=>r.slice(m))};
}

function liftBoard(tiles,mode,budget,seen,cm,system,verify){
 const data=cm(tiles,mode),{n,m,prime,rank,coeff}=system(data,tiles),result=[];
 const stats={n,m,rank,pairs:0,checked:0,integerLayout:0,validGeometry:0,limited:false};
 if(m!==rank)return {stats,result};
 const nl=n>>1,nr=n-nl,L=1<<nl,R=1<<nr;
 function halves(a,start,k){const out=new Uint32Array(1<<k);for(let v=1;v<out.length;v++){const bit=v&-v,q=a[start+31-Math.clz32(bit)]+out[v^bit];out[v]=q>=prime?q-prime:q;}return out;}
 const sl=coeff.map(row=>halves(row,0,nl)),sr=coeff.map(row=>halves(row,nl,nr));
 const resid=Array(n).fill(0);for(let j=m;j<n;j++){const a=1+((j+13)*5471)%8191;for(let i=0;i<n;i++)resid[i]=(resid[i]+coeff[j][i]*a)%prime;}
 const pl=halves(resid,0,nl),pr=halves(resid,nl,nr),bucketWidth=140;
 const order=Array.from({length:m},(_,j)=>j).sort((a,b)=>{
   const score=j=>{let s=0;const q=coeff[j];for(const v of q)s+=Math.min(v,prime-v)>140?1:0;return s;};
   return score(b)-score(a);
 });
 const first=order[0],second=order.find(j=>j!==first&&!coeff[j].every((v,i)=>v===coeff[first][i]||v===(prime-coeff[first][i])%prime))??order[1];
 const bins=new Map(),group=(p,a,b)=>(p*7200+a)*7200+b;
 for(let l=0;l<L;l++){const key=group(pl[l],Math.floor(sl[first][l]/bucketWidth),Math.floor(sl[second][l]/bucketWidth));let s=bins.get(key);if(!s)bins.set(key,s=[]);s.push(l);}
 function buckets(r,j){const lo=1-data.verts[j][1],hi=139-data.verts[j][1],start=(prime-r+lo+prime)%prime,end=(prime-r+hi+prime)%prime;
   const out=[];function add(a,b){for(let i=Math.floor(a/bucketWidth);i<=Math.floor(b/bucketWidth);i++)out.push(i);}
   if(start<=end)add(start,end);else{add(start,prime-1);add(0,end);}return out;}
 for(let r=0;r<R;r++){const target=(prime-pr[r])%prime,a=buckets(sr[first][r],first),b=buckets(sr[second][r],second);
  for(const i of a)for(const j of b){const matches=bins.get(group(target,i,j));if(!matches)continue;stats.pairs+=matches.length;
  for(const l of matches){if(++stats.checked>budget){stats.limited=true;return {stats,result};}let good=true;
   for(let t=m;t<n;t++)if((sl[t][l]+sr[t][r])%prime){good=false;break;}if(!good)continue;
   const coords=new Int16Array(m);for(let t=0;t<m;t++){
    const a=(sl[t][l]+sr[t][r])%prime,b=data.verts[t][1]+(a>prime/2?a-prime:a);
    if(b<=0||b>=140){good=false;break;}coords[t]=b;
   }if(!good)continue;stats.integerLayout++;
   const geometry=[];let mask=0n,area=0;
   for(let t=0;t<n;t++){const T=tiles[t],edges=data.edges;const p=(axis,j,original)=>edges[axis][j]===-1?original:coords[edges[axis][j]];
    const x=p(0,2*t,T[1]),y=p(1,2*t,T[2]),w=p(0,2*t+1,T[1]+T[3])-x,h=p(1,2*t+1,T[2]+T[4])-y;
    const k=Math.min(w,h);if(k<=0||k>48||Math.abs(w-h)!==1){good=false;break;}
    const bit=1n<<BigInt(k-1);if(mask&bit){good=false;break;}mask|=bit;area+=w*h;geometry.push([k,x,y,w,h]);
   }if(!good||area!==19600)continue;
   for(let u=0;u<n&&good;u++)for(let v=0;v<u;v++){const a=geometry[u],b=geometry[v];if(a[1]<b[1]+b[3]&&b[1]<a[1]+a[3]&&a[2]<b[2]+b[4]&&b[2]<a[2]+a[4]){good=false;break;}}
   if(!good)continue;stats.validGeometry++;const hex=mask.toString(16);if(seen.has(hex))continue;
   if(verify(geometry)!==hex)throw Error("coordinate check failed");seen.add(hex);result.push({mask:hex,flips:l+(r<<nl),geometry});
  }}
 }
 return {stats,result};
}

function verify(rows){const cells=new Uint8Array(19600);let mask=0n;for(const [k,x,y,w,h] of rows){if(!(0<x+1&&0<y+1&&0<w&&0<h&&x+w<=140&&y+h<=140&&Math.min(w,h)===k&&Math.max(w,h)===k+1))throw Error("bounds");const b=1n<<BigInt(k-1);if(mask&b)throw Error("duplicate");mask|=b;for(let a=x;a<x+w;a++)for(let b=y;b<y+h;b++)if(++cells[140*b+a]!==1)throw Error("overlap");}if(cells.some(v=>v!==1))throw Error("hole");return mask.toString(16)}

export {contactMatrix, modularSystem, liftBoard};

if (process.argv[1] && import.meta.url.endsWith(process.argv[1])) {
 const input=JSON.parse(readFileSync(process.argv[2],'utf8'));
 const known=new Set(input.seedMasks);
 for (const key of input.seedMasks) {
  const tiles=input.geometry[key];
  if(verify(tiles)!==key)throw Error('seed fails coordinate verification');
  const run=liftBoard(tiles,'segment',2000000,known,contactMatrix,modularSystem,verify);
  console.log(JSON.stringify({base:key,stats:run.stats,added:run.result.map(r=>r.mask)}));
 }
 console.log('distinct inventories',known.size);
}
