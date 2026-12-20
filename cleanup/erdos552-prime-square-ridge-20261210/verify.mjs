// Exact integer regression of finite-plane ridge rigidity and affine lifts.
function verify(){
 const C={matrices:0,pointIdentities:0,regular:0,nontrivialFourierSupport:0,thresholdCases:0,rigid:0,globalLiftChecks:0,intersectionChecks:0};
 const mod=(x,p)=>((x%p)+p)%p;
 const assert=(b,m)=>{if(!b)throw Error(m)};
 function check(p,M){
  C.matrices++;
  const t=M[0].reduce((a,b)=>a+b,0);
  if(!M.every(r=>r.reduce((a,b)=>a+b,0)===t)||!Array.from({length:p},(_,j)=>M.reduce((a,r)=>a+r[j],0)).every(x=>x===t))return;
  C.regular++;
  const counts=Array.from({length:p-1},(_,i)=>Array(p).fill(0));
  for(let x=0;x<p;x++)for(let y=0;y<p;y++)if(M[x][y])for(let u=1;u<p;u++)counts[u-1][mod(x-u*y,p)]++;
  const H=Array.from({length:p-1},(_,i)=>i+1).filter(u=>counts[u-1].some(v=>v!==t));
  if(H.length)C.nontrivialFourierSupport++;
  for(let x=0;x<p;x++)for(let y=0;y<p;y++){
    const q=H.reduce((a,u)=>a+counts[u-1][mod(x-u*y,p)],0);
    assert(q===p*M[x][y]+(H.length-1)*t,'line sum identity');C.pointIdentities++;
  }
  if(t===0||t===p||!H.length||p<=(H.length-1)**2*t)return;
  C.thresholdCases++;
  assert(H.length===1,'nonparallel sparse ridges');
  const u=H[0];for(let x=0;x<p;x++)for(let y=0;y<p;y++)assert(counts[u-1][mod(x-u*y,p)]===p*M[x][y],'not union of lines');
  C.rigid++;
 }
 function perms(p,f,a=[],used=0){if(a.length===p){f(a);return}for(let j=0;j<p;j++)if(!(used>>j&1))perms(p,f,[...a,j],used|1<<j)}
 for(const p of [3,5,7])perms(p,a=>check(p,Array.from({length:p},(_,i)=>Array.from({length:p},(_,j)=>+(j===a[i])))));
 for(const p of [3,5]){const all=[];perms(p,a=>all.push(a));for(let i=0;i<all.length;i++)for(let j=i+1;j<all.length;j++)if(all[i].every((x,k)=>x!==all[j][k]))check(p,Array.from({length:p},(_,x)=>Array.from({length:p},(_,y)=>+(y===all[i][x]||y===all[j][x]))));}
 for(const p of [5,7,11,13,17,19])for(let u=1;u<p;u++)for(let t=1;t<=Math.min(4,p-1);t++)check(p,Array.from({length:p},(_,x)=>Array.from({length:p},(_,y)=>+(mod(x-u*y,p)<t))));
 for(const p of [3,5,7,11]){const n=p*p;
  for(let u=1;u<n;u++)if(u%p)for(let r=0;r<p;r++){
   const S=new Set([r,r+p]);
   for(let a=0;a<p;a++)for(let b=0;b<p;b++)if(mod(a-u*b,p)===r){
    let sum=0;for(let i=0;i<p;i++)for(let j=0;j<p;j++)sum+=+S.has(mod(a+p*i-u*(b+p*j),n));
    assert(sum===2*p,'lift mean');C.globalLiftChecks++;
   }
  }
  for(let u=1;u<n;u++)if(u%p)for(let v=u+1;v<n;v++)if(v%p&&(u-v)%p){
   for(const b of [0,1,p,n-1])for(const c of [0,1,p,n-1]){
    let z=0;for(let y=0;y<n;y++)if(mod(u*y+b-v*y-c,n)===0)z++;
    assert(z===1,'distinct slope intersection');C.intersectionChecks++;
   }
  }
 }
 return C;
}
console.log(JSON.stringify(verify(),null,2));
