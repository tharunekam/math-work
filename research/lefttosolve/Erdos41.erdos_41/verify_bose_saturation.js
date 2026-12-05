// Exact finite checks of cubic Bose-Chowla fourth-correlation bounds.
// Node.js, no packages. Prime base fields; all computations are integers.
const assert = (v,msg) => { if(!v) throw Error(msg); };
function field(p){
  const M=p**3-1;
  const mod=x=>((x%p)+p)%p;
  let c0,c1,c2,found=false;
  outer: for(c2=0;c2<p;c2++)for(c1=0;c1<p;c1++)for(c0=1;c0<p;c0++){
    let root=false;
    for(let x=0;x<p;x++)if(mod(x*x*x+c2*x*x+c1*x+c0)===0){root=true;break;}
    if(!root){found=true;break outer;}
  }
  assert(found,'no irreducible cubic');
  const dec=a=>[a%p,Math.floor(a/p)%p,Math.floor(a/(p*p))];
  const enc=a=>a[0]+p*a[1]+p*p*a[2];
  function mul(a,b){
    const A=dec(a),B=dec(b),C=[0,0,0,0,0];
    for(let i=0;i<3;i++)for(let j=0;j<3;j++)C[i+j]+=A[i]*B[j];
    for(let k=4;k>=3;k--){
      const t=mod(C[k]);
      C[k-3]-=t*c0; C[k-2]-=t*c1; C[k-1]-=t*c2;
    }
    return enc(C.slice(0,3).map(mod));
  }
  function power(a,n){let r=1;while(n){if(n%2)r=mul(r,a);a=mul(a,a);n=Math.floor(n/2);}return r;}
  const factors=[];let n=M;
  for(let d=2;d*d<=n;d++)if(n%d===0){factors.push(d);while(n%d===0)n/=d;}
  if(n>1)factors.push(n);
  let g=2;while(g<=M && factors.some(d=>power(g,M/d)===1))g++;
  assert(g<=M,'no primitive element');
  const log=new Int32Array(M+1).fill(-1);let x=1;
  for(let j=0;j<M;j++){assert(log[x]===-1,'early return');log[x]=j;x=mul(x,g);}
  assert(x===1,'not cyclic');
  function cloud(theta){const v=dec(theta);return Array.from({length:p},(_,a)=>log[enc([mod(v[0]+a),v[1],v[2]])]);}
  return {M,cloud};
}
function pairData(B,M){
  const pair=[];
  for(let i=0;i<B.length;i++)for(let j=i;j<B.length;j++)pair.push({i,j,s:(B[i]+B[j])%M});
  assert(new Set(pair.map(x=>x.s)).size===pair.length,'pair collision');
  const R=new Uint32Array(M), byVertex=Array.from({length:B.length},()=>new Map());
  // Store role bits per vertex and shift only for the smaller examples.
  const checkIncidence=B.length<=23;
  const D=new Set();
  for(const a of B)for(const b of B)if(a!==b)D.add((a-b+M)%M);
  assert(D.size===B.length*(B.length-1),'ordinary difference collision');
  for(const a of pair)for(const b of pair){
    const d=(a.s-b.s+M)%M;R[d]++;
    if(checkIncidence && d!==0 && !D.has(d)){
      for(const i of new Set([a.i,a.j])){
        const x=byVertex[i].get(d)||0;assert(!(x&1),'positive incidence');byVertex[i].set(d,x|1);
      }
      for(const i of new Set([b.i,b.j])){
        const x=byVertex[i].get(d)||0;assert(!(x&2),'negative incidence');byVertex[i].set(d,x|2);
      }
    }
  }
  return {R,D};
}
let shifts=0,robust=0,clouds=0;
for(const p of [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]){
  const {M,cloud}=field(p), step=p*p+p+1;
  let missing=0,minGeneric=p*p;
  for(const theta of [p,p*p,p+p*p]){
    const B=cloud(theta), {R,D}=pairData(B,M);clouds++;
    for(let d=1;d<M;d++){
      if(d%step===0)assert(R[d]===0,'subfield difference');
      else {
        const deficit=p-2-4*R[d];
        assert(deficit<=0 || deficit*deficit<=9*p,'Weil lower bound');
        if(p>=17)assert(R[d]>0,'missing large-field shift');
        if(!R[d])missing++;
        if(D.has(d))assert(R[d]===p,'ordinary difference multiplicity');
        else minGeneric=Math.min(minGeneric,R[d]);
      }
      shifts++;
    }
    // Direct 3S-2S coverage for full cloud, and deletions certified by theorem.
    const deletions=Math.max(0,Math.ceil((p-2-3*Math.sqrt(p))/8)-1);
    for(const t of new Set([0,deletions])){
      const S=B.slice(t);
      if(S.length<4 || !(8*t < p-2-3*Math.sqrt(p)))continue;
      const {R:rs}=pairData(S,M);
      const covered=new Uint8Array(M);
      for(let d=0;d<M;d++)if(rs[d])for(const b of S)covered[(d+b)%M]=1;
      const full=new Set(B);
      for(let x=0;x<M;x++)if(!full.has(x)){assert(covered[x],'external point not covered');robust++;}
    }
  }
  console.log({p,missing,minGeneric});
}
console.log({clouds,shifts,robust});
