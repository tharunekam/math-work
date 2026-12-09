'use strict';
// Classify strictly ordered real coordinate differences up to a common factor.
function linePatterns(n,q){
 const roots=[],hits=new Map(),free=[],stats={nodes:0,raw:0},gcd=(a,b)=>{a=Math.abs(a);b=Math.abs(b);while(b)[a,b]=[b,a%b];return a;};
 function norm(r){const a=r.reduce(gcd,0)||1,sign=r.find(x=>x)<0?-1:1;return r.map(v=>v*sign/a);}
 const Z=()=>Array(q).fill(0);
 function add(basis,row){let r=row;for(let k=0;k<q;k++)if(r[k]&&basis[k]){const d=gcd(r[k],basis[k][k]),u=basis[k][k]/d,v=r[k]/d;r=norm(r.map((x,i)=>x*u-v*basis[k][i]));}
  let p=r.findIndex(x=>x);if(p<0)return basis;const b=basis.slice();r=norm(r);
  for(let k=0;k<q;k++)if(b[k]?.[p]){const d=gcd(b[k][p],r[p]),u=r[p]/d,v=b[k][p]/d;b[k]=norm(b[k].map((x,i)=>x*u-v*r[i]));}b[p]=r;return b;
 }
 function run(pos){
  const pairs=[];for(let j=2;j<n;j++)for(let i=1;i<j;i++)pairs.push([pos[i],pos[j]]);
  const queue=pairs.sort((a,b)=>a[1]-b[1]||b[0]-a[0]);
  function positive(B){
   const fs=Array.from({length:q},(_,i)=>i).filter(i=>!B[i]);
   let A=[];for(let j=0;j<q;j++){let x=Z();x[j]=1;if(j)x[j-1]=-1;
    for(let k=0;k<q;k++)if(x[k]&&B[k]){const t=x[k],u=B[k][k],g=gcd(t,u);x=x.map((v,i)=>v*(u/g)-B[k][i]*(t/g));}
    A.push(fs.map(k=>x[k]));
   }for(let k=0;k<fs.length;k++){const hi=A.filter(r=>r[k]>0),lo=A.filter(r=>r[k]<0),next=A.filter(r=>!r[k]);
    for(const a of hi)for(const b of lo){const g=gcd(a[k],b[k]);let r=a.map((x,i)=>x*(-b[k]/g)+b[i]*(a[k]/g));if(r.some(v=>!Number.isSafeInteger(v)))throw Error('nonintegral projection');const d=r.reduce(gcd,0)||1;next.push(r.map(x=>x/d));}
    A=[...new Map(next.map(v=>[v.join(','),v])).values()];if(A.some(r=>r.every(x=>!x)))return false;
   }return true;
  }
  function search(z,B,used){
   stats.nodes++;const available=Array.from({length:q},(_,i)=>i).filter(i=>!B[i]);
   if(!available.length)return;
   if(available.length===1){const v=available[0],den=B.filter(Boolean).map(r=>r.find(x=>x)).reduce((a,b)=>a/gcd(a,b)*b,1),val=B.map((r,i)=>r?-r[v]*den/r[i]:den);
    if(val[0]<=0||val.some((x,i)=>i&&x<=val[i-1]))return;
    const P=pos.map(i=>i?val[i-1]:0),V=new Set();for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)V.add(P[j]-P[i]);
    if(V.size!==q||[...V].some(x=>!val.includes(x)))return;
    const d=P.reduce(gcd,0),A=P.map(x=>x/d),rev=A.map(x=>A.at(-1)-x).reverse(),key=[A.join(','),rev.join(',')].sort()[0];hits.set(key,key.split(',').map(Number));stats.raw++;return;
   }
   if(z===queue.length){if(used===(1<<q)-1&&positive(B))free.push({pos,B});return;}
   const [a,b]=queue[z];
   for(let c=1;c<b;c++){let row=Z();row[b-1]++;row[a-1]--;row[c-1]--;const C=add(B,row);
    // Every rank and every successive rank gap is strictly positive.
    let ok=true;for(let j=0;j<q&&ok;j++){
      let x=Z();x[j]=1;if(j)x[j-1]=-1;
      for(let k=0;k<q;k++)if(x[k]&&C[k]){const t=x[k],u=C[k][k],g=gcd(t,u);x=x.map((v,i)=>v*(u/g)-C[k][i]*(t/g));}
      if(x.every(v=>v<=0))ok=false;
    }if(ok)search(z+1,C,used|(1<<(c-1)));
   }
  }
  search(0,Array(q).fill(null),pos.slice(1).reduce((a,c)=>a|(1<<(c-1)),0));
 }
 function choose(pos,i){if(pos.length===n-1){run([...pos,q]);return;}
  for(let j=i;j<q;j++)choose([...pos,j],j+1);
 }choose([0],1);
 return {n,q,statistics:stats,patterns:[...hits.values()],free};
}
module.exports={linePatterns};
if(require.main===module)console.log(JSON.stringify(linePatterns(...process.argv.slice(2).map(Number))));
