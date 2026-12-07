// Independent exact reconstruction using feature cross products, not determinant-form coefficients.
function gcd(a,b){a=Math.abs(a);b=Math.abs(b);while(b)[a,b]=[b,a%b];return a}
const gc=xs=>xs.reduce(gcd,0), det=(u,v)=>u[0]*v[1]-u[1]*v[0],diff=(u,v)=>u.map((x,i)=>x-v[i]);
const feat=([x,y])=>[x*x,x*y,y*y],cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]],dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0);
const assert=x=>{if(!x)throw Error("audit failed")},cover=(q,blocks)=>q>0&&blocks.every(b=>b.some(p=>q%p===0));
function* choose(arr,k,i=0,p=[]){if(k===0){yield p.slice();return}for(let j=i;j<=arr.length-k;j++){p.push(arr[j]);yield*choose(arr,k-1,j+1,p);p.pop()}}
function reconstruct(W,blocks){
 const D=[];for(let x=1-W;x<=0;x++)for(let y=1-W;y<W;y++)if(x<0||y<0)D.push([x,y]);
 const L=D.length,F=D.map(feat),M=new Map,stats=[0,0,0,0,0];
 for(let i=0;i<L;i++)for(let j=i+1;j<L;j++){let C=det(D[i],D[j]);if(!C)continue;
  for(let k=j+1;k<L;k++){let A=det(D[j],D[k]),B=det(D[k],D[i]);if(!A||!B)continue;stats[0]++;let P=Math.abs(A*B*C);if(!cover(P,blocks))continue;stats[1]++;
   let q=cross(diff(F[i],F[j]),diff(F[i],F[k]));let d=4*q[0]*q[2]-q[1]**2;if(d<=0)continue;stats[2]++;
   assert(d===4*A*A*B*B-(C*C-A*A-B*B)**2);
   if(dot(q,F[i])<0)q=q.map(t=>-t);
   assert(dot(q,F[i])===P&&dot(q,F[j])===P&&dot(q,F[k])===P&&q[0]>0);
   if(Math.floor(Math.sqrt(d))**2!==d)continue;stats[3]++;
   let g=gc(q);q=q.map(x=>x/g);if(!cover(P/g,blocks))continue;stats[4]++;M.set(q.join(","),q)
  }
 }
 return {stats,forms:[...M.values()]}
}
function* indices(m){let i=0;for(;m;m>>=1n,i++)if(m&1n)yield i}
function count(m){let n=0;for(;m;m&=m-1n)n++;return n}
function extensions(W,blocks,forms){
 const P=[];for(let y=0;y<W;y++)for(let x=0;x<W;x++)P.push([x,y]);const L=P.length,bit=Array.from({length:L},(_,i)=>1n<<BigInt(i)),ns=[4,5,6,8],out=ns.map(n=>({n,anchors:0,extendible:0,raw:0,primitive:0,gcdHistogram:{}}));
 for(const q of forms){
  const E=Array(L).fill(0n),V=Array.from({length:L},()=>new Int32Array(L));
  for(let i=0;i<L;i++)for(let j=0;j<i;j++){let a=dot(q,feat(diff(P[i],P[j])));if(cover(a,blocks)){E[i]|=bit[j];E[j]|=bit[i];V[i][j]=V[j][i]=a}}
  for(let a=0;a<L;a++){
   const map=new Map;for(let b of indices(E[a])){let z=V[a][b];if(!map.has(z))map.set(z,[]);map.get(z).push(b)}
   for(let ys of map.values())for(const B0 of choose(ys,3)){
    let I=B0.reduce((m,b)=>m&E[b],(1n<<BigInt(L))-1n);assert((I&bit[a])!==0n);
    for(let r of out){r.anchors++;if(count(I)<r.n)continue;r.extendible++;
     for(let Arest of choose([...indices(I&~bit[a])],r.n-1)){
      let A=[a,...Arest],J=A.reduce((m,i)=>m&E[i],(1n<<BigInt(L))-1n);if(count(J)<r.n)continue;
      for(let b of B0)J&=~bit[b];
      for(let Btail of choose([...indices(J)],r.n-3)){
       r.raw++;let B=B0.concat(Btail),S=[...new Set(A.flatMap(i=>B.map(j=>V[i][j])))],g=gc(S);r.gcdHistogram[g]=(r.gcdHistogram[g]||0)+1;
       if(S.every(v=>cover(v/g,blocks)))r.primitive++;
      }
     }
    }
   }
  }
 }
 return out
}
function audit(){
 const scopes=[];for(let W=6;W<=11;W++)for(let blocks of [[[5,13],[17,29]],[[5,13,17],[29,37,41]]]){
  if(W===11&&blocks[0].length===3)continue;
  const {stats,forms}=reconstruct(W,blocks);scopes.push({W,blocks,stats,forms:forms.length,extensions:extensions(W,blocks,forms)});
 }
 return scopes
}

console.log(JSON.stringify(audit(),null,2));
