import { pathToFileURL } from 'node:url';
import fs from "node:fs";

export const determinantWalk = function cylinderWalk(n){
 const mod=x=>(x%n+n)%n;
 function eg(a,b){if(!b)return[a,1,0];const [g,x,y]=eg(b,a%b);return [g,y,x-Math.floor(a/b)*y]}
 const ranks=new Int32Array(n*n).fill(-1), cols=[];
 for(let a=0;a<n;a++)for(let c=0;c<n;c++){const[g,x,y]=eg(a,c),[d,s]=eg(g,n);if(d!==1)continue;ranks[a*n+c]=cols.length;cols.push([a,c,mod(x*s),mod(y*s)])}
 const size=cols.length*n, rot=new Uint32Array(size), ir=new Uint32Array(size),J=new Int32Array(cols.length);
 for(let i=0;i<cols.length;i++){const[a,c,u,v]=cols[i];J[i]=ranks[mod(-c)*n+a];for(let k=0;k<n;k++){const b=mod(k*a-v),d=mod(k*c+u),j=ranks[b*n+d],[,,w,z]=cols[j],t=j*n+mod(-w*a-z*c);rot[i*n+k]=t;ir[t]=i*n+k}}
 const d=new Uint8Array(size),Q=new Uint32Array(size),id=ranks[n]*n;Q[0]=id;d[id]=1;let len=1,D=0;for(let i=0;i<len;i++){const g=Q[i],k=g%n,h=d[g]+1;for(const z of [k===0?g+n-1:g-1,k===n-1?g-n+1:g+1,rot[g],ir[g]])if(!d[z]){d[z]=h;Q[len++]=z;D=Math.max(D,h-1)}}if(len!==size)throw Error("reach "+n);
 const hist=new Uint32Array(D+1),grid=new Uint32Array((D+1)*cols.length),second=new Uint32Array((D+1)*cols.length);for(let i=0;i<size;i++){const h=d[i]-1;hist[h]++;grid[h*cols.length+Math.floor(i/n)]++;second[h*cols.length+Math.floor(rot[i]/n)]++}
 function makePlan(n,columns,parity,kind='c'){
 function gcd(a,b){return b?gcd(b,a%b):a}
 const lower=Array.from({length:n},()=>[]),upper=Array.from({length:n},()=>[]);
 columns.forEach(([u,v],i)=>{lower[v].push([u,i]);upper[u].push([v,i])});
 const output=[];
 for(let fixed=0;fixed<n;fixed++){
  const g=gcd(fixed,n),even=(n/g)%2===0,split=parity>=0&&even,m=split?2*g:g,cap=parity>=0&&!even?g/2:g;
  const collect=xs=>{const q=new Map;for(const[t,i]of xs){if(!q.has(t%m))q.set(t%m,[]);q.get(t%m).push(i)}return q};
  const L=collect((kind==='c'?lower:upper)[fixed]),R=kind!=='a'?L:collect(lower[fixed]);
  for(const [t,rows]of L){const eligible=[...R.keys()].filter(u=>{
    if((t*u+(kind==='a'?1:-1))%g!==0)return false;
    if(!split)return true;
    if(fixed%2===1)return ((kind==='a'?0:1)+t+u)%2===parity;
    if(kind==='a')return (t*u+1-((parity+1)%2)*g)%m===0;
    return (t*u-1-parity*g)%m===0;
  });if(eligible.length!==1)throw Error("fiber");output.push([rows,R.get(eligible[0]),cap])}
 }
 return output;
}
function boxBound(left,right,capacity){
 const a=left.slice().sort((u,v)=>v-u),b=right.slice().sort((u,v)=>v-u);let j=b.length,lsum=0,rsum=b.reduce((t,x)=>t+x,0),best=rsum;
 for(let i=1;i<=a.length;i++){lsum+=a[i-1];const t=capacity*i;while(j&&b[j-1]<=t){rsum-=b[--j]}best=Math.max(best,lsum+rsum-j*t)}
 return best
}
function capacityCut(used,ext,used2,ext2,blocks){let total=0;for(const [rows,cols,cap]of blocks){const a=rows.map(i=>ext[i]),b=cols.map(i=>ext2[i]),A=rows.map(i=>ext[i]+used[i]),B=cols.map(i=>ext2[i]+used2[i]);const h=rows.reduce((t,i)=>t+used[i],0),j=cols.reduce((t,i)=>t+used2[i],0);if(h!==j)throw Error("total "+[h,j]);total+=Math.max(boxBound(a,b,cap),boxBound(A,B,cap)-h)}return total}
 const plans=[-1,...(n%2===0?[0,1]:[])].map(p=>['c','b','a'].map(k=>makePlan(n,cols,p,k)));
 function mixed(V,E,W,F,p){const P=plans[p];return Math.max(capacityCut(V,E,V,E,P[0]),capacityCut(W,F,W,F,P[1]),capacityCut(V,E,W,F,P[2]))}
 const Jp=cols.map(([a,c])=>ranks[mod(a+c)*n+c]),Jm=cols.map(([a,c])=>ranks[mod(a-c)*n+c]);const tail=new Int32Array(cols.length).fill(n),prefix=new Int32Array(cols.length),tail2=new Int32Array(cols.length).fill(n),prefix2=new Int32Array(cols.length);function cut(V,W){const ext=new Int32Array(cols.length),sec=new Int32Array(cols.length);for(let i=0;i<cols.length;i++){const k=V[i],right=k?Math.min(n,k+2):0,j=J[i],l=J[J[j]];sec[i]=Math.max(W[i],W[j],W[l],W[Jp[i]],W[Jm[i]],V[i],V[J[j]])-W[i];ext[i]=Math.max(right,V[j],V[l],V[Jp[i]],V[Jm[i]],W[i],W[J[j] ])-k}return mixed(V,ext,W,sec,0)}
 const A=[new Int32Array(cols.length),new Int32Array(cols.length)],B=[new Int32Array(cols.length),new Int32Array(cols.length)];const A2=[new Int32Array(cols.length),new Int32Array(cols.length)],B2=[new Int32Array(cols.length),new Int32Array(cols.length)];for(let h=0;h<=D;h++)for(let i=0;i<cols.length;i++){B[h%2][i]+=grid[h*cols.length+i];B2[h%2][i]+=second[h*cols.length+i]}function parity(U,W,p){const ext=new Int32Array(cols.length),sec=new Int32Array(cols.length);for(let i=0;i<cols.length;i++){const z=U[p][i],j=J[i],l=J[J[j]];sec[i]=Math.max(0,Math.max(W[p][j],W[p][l],W[p][Jp[i]],W[p][Jm[i]],U[p][i],U[p][J[j]])-W[1-p][i]);ext[i]=Math.max(0,Math.max(z?Math.min(n/2,z+1):0,U[p][j],U[p][l],U[p][Jp[i]],U[p][Jm[i]],W[p][i],W[p][J[j]])-U[1-p][i])}return mixed(U[1-p],ext,W[1-p],sec,2-p)}const asc=[],desc=[],pas=[],pds=[];for(let h=0;h<=D;h++){if(h>0){desc[h]=cut(tail,tail2);if(n%2===0)pds[h]=parity(B,B2,h%2)}for(let i=0;i<cols.length;i++){const v=grid[h*cols.length+i];tail[i]-=v;prefix[i]+=v;B[h%2][i]-=v;A[h%2][i]+=v;const w=second[h*cols.length+i];tail2[i]-=w;prefix2[i]+=w;A2[h%2][i]+=w;B2[h%2][i]-=w}if(h<D){asc[h]=cut(prefix,prefix2);if(n%2===0)pas[h]=parity(A,A2,h%2)}}
 const peak=hist.indexOf(Math.max(...hist));return{n,D,peak,spheres:[...hist],prefix_external:asc,tail_external:desc,prefix_parity:pas,tail_parity:pds};
};

const measure = function measure(old,rows){const keys=["prefix_external","prefix_parity","tail_external","tail_parity"],better=Object.fromEntries(keys.map(k=>[k,{strict:0,units:0}])),newComparisons=[];const counts={rising:0,falling:0};for(const q of rows){const o=old[q.n-3];for(const k of keys){const early=k.startsWith('prefix');for(let h=early?0:1;h<=(early?q.D-1:q.D);h++){const now=q[k][h]??0,prior=o[k][h]??0;if(now<prior||now>q.spheres[early?h+1:h-1])throw Error('unverified bound');if(now>prior){better[k].strict++;better[k].units+=now-prior;}}}for(let i=0;i<=q.D;i++){const k=i<q.peak?'prefix':i>q.peak?'tail':null;if(!k)continue;const m=r=>Math.max(r[k+'_external'][i]??0,r[k+'_parity'][i]??0);if(m(q)>=q.spheres[i]){counts[k==='prefix'?'rising':'falling']++;if(m(o)<q.spheres[i])newComparisons.push({n:q.n,radius:i,side:k,old:m(o),new:m(q),sphere:q.spheres[i]});}}}return {count:rows.length,counts,better,newComparisons}};
if (process.argv[1] && pathToFileURL(process.argv[1]).href === import.meta.url) {
  const base = JSON.parse(fs.readFileSync(new URL("two-column-profile-results.json",import.meta.url),"utf8")).rows;
  const expected = JSON.parse(fs.readFileSync(new URL("determinant-capacity-results.json",import.meta.url),"utf8"));
  const rows = base.map(row=>determinantWalk(row.n));
  for(let i=0;i<base.length;i++) if(String(base[i].spheres)!==String(rows[i].spheres)) throw Error("original source sphere mismatch");
  const actual=measure(base,rows);
  if(JSON.stringify(expected)!==JSON.stringify(actual)) throw Error("capacity replay mismatch");
  console.log(JSON.stringify(actual));
}
