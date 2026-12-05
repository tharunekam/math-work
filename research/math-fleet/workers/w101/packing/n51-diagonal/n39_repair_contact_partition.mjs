// Exact orientation and contact-collapse experiment on the N=39 desk near-packing.
// Run the module, passing the checked JSON receipt as the first argument.
import {readFileSync} from 'node:fs';

function contactMatrix(tiles,mode="segment",side=140){
 const n=tiles.length,verts=[],edges=[];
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

function shapeSystem(tiles,side,axes,cm,mode="segment"){
 const originalSide=Math.max(...tiles.map(p=>p[1]+p[3])),delta=side-originalSide;const data=cm(tiles,mode,originalSide),n=tiles.length,m=data.verts.length,prime=1000003,oriented=axes.map((a,i)=>a===-1?i:-1).filter(i=>i>=0),F=oriented.length;
 const mod=x=>(x%prime+prime)%prime;
 function inv(a){let t=1;for(let e=prime-2;e;e>>=1){if(e&1)t=t*a%prime;a=a*a%prime;}return t;}
 const rows=data.D.map((D,i)=>{const ax=axes[i],out=Array(m+F+1).fill(0),p=tiles[i];if(ax<0){
  for(let j=0;j<m;j++)out[j]=D[j];out[m+oriented.indexOf(i)]=-2;out[m+F]=1-p[3]+p[4]-delta*((p[1]+p[3]===originalSide?1:0)-(p[2]+p[4]===originalSide?1:0));
 }else{const edge=data.edges[ax];if(edge[2*i]>=0)out[edge[2*i]]--;if(edge[2*i+1]>=0)out[edge[2*i+1]]++;out[m+F]=-(ax?p[4]:p[3])-delta*(p[ax?2:1]+p[ax?4:3]===originalSide?1:0);}return out;});
 let rank=0;const pivots=[];
 for(let j=0;j<m;j++){const p=rows.findIndex((r,i)=>i>=rank&&r[j]);if(p<0)continue;
  [rows[p],rows[rank]]=[rows[rank],rows[p]];const top=rows[rank],v=inv(mod(top[j]));for(let k=j;k<m+F+1;k++)top[k]=mod(top[k]*v);
  for(let i=0;i<n;i++)if(i!==rank&&rows[i][j]){const c=rows[i][j];for(let k=j;k<m+F+1;k++)rows[i][k]=mod(rows[i][k]-c*top[k]);}
  pivots.push(j);rank++;
 }
 return {prime,rank,m,n,coeff:rows.map(r=>r.slice(m,m+F)),constant:rows.map(r=>r[m+F]),data,oriented,F,pivots};
}

function liftShape(tiles,side,axes,maxLabel,mode,budget,seen,cm,system,verify){
 const {n,m,F,prime,rank,coeff,constant,data}=system(tiles,side,axes,cm,mode),result=[];
 const originalSide=Math.max(...tiles.map(p=>p[1]+p[3]));
 const stats={n,m,rank,pairs:0,checked:0,integerLayout:0,validGeometry:0,limited:false};
 if(m!==rank)return {stats,result};
 const nl=F>>1,nr=F-nl,L=1<<nl,R=1<<nr;
 function halves(a,start,k){const out=new Uint32Array(1<<k);for(let v=1;v<out.length;v++){const bit=v&-v,q=a[start+31-Math.clz32(bit)]+out[v^bit];out[v]=q>=prime?q-prime:q;}return out;}
 const sl=coeff.map(row=>halves(row,0,nl)),sr=coeff.map(row=>halves(row,nl,nr));
 let offset=0;const resid=Array(F).fill(0);for(let j=m;j<n;j++){const a=1+((j+13)*5471)%8191;offset=(offset+constant[j]*a)%prime;for(let i=0;i<F;i++)resid[i]=(resid[i]+coeff[j][i]*a)%prime;}
 const pl=halves(resid,0,nl),pr=halves(resid,nl,nr),bucketWidth=140;
 const order=Array.from({length:m},(_,j)=>j).sort((a,b)=>{
   const score=j=>{let s=0;const q=coeff[j];for(const v of q)s+=Math.min(v,prime-v)>140?1:0;return s;};
   return score(b)-score(a);
 });
 const first=order[0],second=order.find(j=>j!==first&&!coeff[j].every((v,i)=>v===coeff[first][i]||v===(prime-coeff[first][i])%prime))??order[1];
 const bins=new Map(),group=(p,a,b)=>(p*7200+a)*7200+b;
 for(let l=0;l<L;l++){const key=group(pl[l],Math.floor(sl[first][l]/bucketWidth),Math.floor(sl[second][l]/bucketWidth));let s=bins.get(key);if(!s)bins.set(key,s=[]);s.push(l);}
 function buckets(r,j){const lo=-data.verts[j][1],hi=side-data.verts[j][1],start=(prime-r+lo+prime)%prime,end=(prime-r+hi+prime)%prime;
   const out=[];function add(a,b){for(let i=Math.floor(a/bucketWidth);i<=Math.floor(b/bucketWidth);i++)out.push(i);}
   if(start<=end)add(start,end);else{add(start,prime-1);add(0,end);}return out;}
 for(let r=0;r<R;r++){const target=(2*prime-offset-pr[r])%prime,a=buckets((sr[first][r]+constant[first])%prime,first),b=buckets((sr[second][r]+constant[second])%prime,second);
  for(const i of a)for(const j of b){const matches=bins.get(group(target,i,j));if(!matches)continue;stats.pairs+=matches.length;
  for(const l of matches){if(++stats.checked>budget){stats.limited=true;return {stats,result};}let good=true;
   for(let t=m;t<n;t++)if((sl[t][l]+sr[t][r]+constant[t])%prime){good=false;break;}if(!good)continue;
   const coords=new Int16Array(m);for(let t=0;t<m;t++){
    const a=(sl[t][l]+sr[t][r]+constant[t])%prime,b=data.verts[t][1]+(a>prime/2?a-prime:a);
    if(b<0||b>side){good=false;break;}coords[t]=b;
   }if(!good)continue;stats.integerLayout++;
   const geometry=[];let mask=0n,area=0;
   for(let t=0;t<n;t++){const T=tiles[t],edges=data.edges;const p=(axis,j,original)=>edges[axis][j]===-1?(original===originalSide?side:original):coords[edges[axis][j]];
    const x=p(0,2*t,T[1]),y=p(1,2*t,T[2]),w=p(0,2*t+1,T[1]+T[3])-x,h=p(1,2*t+1,T[2]+T[4])-y;
    if(axes[t]>=0){if((axes[t]?h:w)!==0){good=false;break;}continue;}
    const k=Math.min(w,h);if(k<=0||k>maxLabel||Math.abs(w-h)!==1){good=false;break;}
    const bit=1n<<BigInt(k-1);if(mask&bit){good=false;break;}mask|=bit;area+=w*h;geometry.push([k,x,y,w,h]);
   }if(!good||area!==side*side)continue;
   for(let u=0;u<geometry.length&&good;u++)for(let v=0;v<u;v++){const a=geometry[u],b=geometry[v];if(a[1]<b[1]+b[3]&&b[1]<a[1]+a[3]&&a[2]<b[2]+b[4]&&b[2]<a[2]+a[4]){good=false;break;}}
   if(!good)continue;stats.validGeometry++;const hex=mask.toString(16);if(seen.has(hex))continue;
   if(verify(side,geometry)!==hex)throw Error("coordinate check failed");seen.add(hex);result.push({mask:hex,flips:l+(r<<nl),geometry});
  }}
 }
 return {stats,result};
}

function removeUnused(cm,axes){return function reduced(tiles,mode,side){const g=cm(tiles,mode,side);const visible=new Set();for(let i=0;i<tiles.length;i++)for(let a=0;a<2;a++)if(axes[i]===-1||axes[i]===a){for(const j of [2*i,2*i+1])if(g.edges[a][j]>=0)visible.add(g.edges[a][j]);}const ids=g.verts.map((_,i)=>i).filter(i=>visible.has(i)),newId=new Map(ids.map((j,i)=>[j,i]));return {verts:ids.map(j=>g.verts[j]),D:g.D.map(d=>ids.map(j=>d[j])),edges:g.edges.map(e=>e.map(x=>newId.get(x)??-1))};};}

function verifySized(side,rows){const cover=new Uint8Array(side*side);let mask=0n;for(const [k,x,y,w,h] of rows){if(Math.min(x,y)<0||x+w>side||y+h>side||k<=0||k!==Math.min(w,h)||Math.abs(w-h)!==1)throw Error("bounds");const bit=1n<<BigInt(k-1);if(mask&bit)throw Error("duplicate");mask|=bit;for(let i=x;i<x+w;i++)for(let j=y;j<y+h;j++)if(++cover[j*side+i]!==1)throw Error("overlap");}if(cover.some(v=>v!==1))throw Error("hole");return mask.toString(16);}

export {contactMatrix,shapeSystem,liftShape,removeUnused,verifySized};

if (process.argv[1] && import.meta.url.endsWith(process.argv[1])) {
 const input=JSON.parse(readFileSync(process.argv[2],'utf8'));
 const parts=input.reference.B.concat(input.reference.H);
 const seen=new Set();
 for(let i=1;i<parts.length;i++)for(let j=0;j<i;j++)for(let a=0;a<2;a++)for(let b=0;b<2;b++){
  const axes=parts.map(()=>-1);axes[i]=a;axes[j]=b;
  const model=removeUnused(contactMatrix,axes);
  const run=liftShape(parts,134,axes,39,'segment',500000,seen,model,shapeSystem,verifySized);
  if(run.stats.limited||run.stats.m!==run.stats.rank)throw Error('incomplete orientation enumeration');
  if(run.stats.validGeometry)console.log(JSON.stringify({i,j,a,b,run}));
 }
 console.log('distinct repaired large inventories',seen.size);
}
