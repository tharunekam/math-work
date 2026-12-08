"use strict";
function pc(x){let r=0;while(x){++r;x&=x-1;}return r;}
function rank(rows,n) {
  const B=rows.slice();let r=0;
  for(let j=0;j<n;++j){
    let p=r;while(p<B.length&&!(B[p]&(1<<j)))++p;
    if(p===B.length)continue;
    [B[p],B[r]]=[B[r],B[p]];
    for(let i=r+1;i<B.length;++i)if(B[i]&(1<<j))B[i]^=B[r];
    ++r;
  }
  return r;
}
function kernel(rows,n){
  const A=rows.slice(),pivots=[];let r=0;
  for(let j=0;j<n;++j){
    let p=r;while(p<n&&!(A[p]&(1<<j)))++p;
    if(p===n)continue;
    [A[p],A[r]]=[A[r],A[p]];
    for(let i=0;i<n;++i)if(i!==r&&(A[i]&(1<<j)))A[i]^=A[r];
    pivots.push(j);++r;
  }
  const K=[];
  for(let j=0;j<n;++j)if(!pivots.includes(j)){
    let v=1<<j;for(let a=0;a<r;++a)if(A[a]&(1<<j))v|=1<<pivots[a];
    K.push(v);
  }
  if(K.some(x=>rows.some(y=>pc(x&y)%2)))throw Error("kernel");
  return K;
}
function residual(rows,d,n){
  const A=rows.map((x,i)=>x|(d&(1<<i))),K=kernel(A,n),l=K.length;
  const B=K.map(x=>K.reduce((m,y,j)=>{
    let z=0;for(let i=0;i<n;++i)if(x&(1<<i))z+=pc(A[i]&y);
    if(z%2)throw Error("lift is not even");
    return m|(((z>>1)&1)<<j);
  },0));
  const coords=Array.from({length:n},(_,i)=>K.reduce((m,x,j)=>m|(((x>>i)&1)<<j),0));
  let best=l+1,witness=0;
  for(let j=0;j<1<<n;++j){
    const t=j^(j>>1);
    if(j){const v=coords[31-Math.clz32(j&-j)];for(let q=0;q<l;++q)if(v&(1<<q))B[q]^=v;}
    const r=rank(B,l);
    if(r<best){best=r;witness=t;}
    if(best===0)break;
  }
  return {binaryRank:n-l,minResidual:best,upperMask:witness,modFourRank:n-l+best};
}
function main(){
  const n=17,squares=[1,2,4,8,9,13,15,16];
  const rows=Array.from({length:n},(_,i)=>squares.reduce((m,v)=>m|(1<<((v+i)%n)),0));
  const group=squares.flatMap(a=>Array.from({length:n},(_,b)=>Array.from({length:n},(_,i)=>(a*i+b)%n)));
  const B=1<<n,hist=Array(n+1).fill(0),byRank=Array.from({length:n+1},()=>[]);
  for(let d=0;d<B;++d){
    const r=rank(rows.map((x,i)=>x|(d&(1<<i))),n);
    ++hist[r];byRank[r].push(d);
  }
  let incumbent=n,coverage=0;const classes=[],seen=new Uint8Array(B);
  for(let r=0;r<incumbent;++r)for(const d of byRank[r]){
    if(r>=incumbent)break;
    if(seen[d])continue;
    const orbit=new Set(group.map(f=>f.reduce((m,k,i)=>m|(((d>>i)&1)<<k),0)));
    for(const a of orbit)seen[a]=1;
    const result=residual(rows,d,n);
    if(result.binaryRank!==r)throw Error("rank mismatch");
    incumbent=Math.min(incumbent,result.modFourRank);
    classes.push({lowerMask:d,orbit:orbit.size,...result});coverage+=orbit.size;
  }
  for(let r=0;r<incumbent;++r)
    if(byRank[r].some(x=>!seen[x]))throw Error("missing competitive diagonal");
  return {graph:"Paley(17)",binaryDiagonalCount:B,binaryRankHistogram:hist,
    binaryFreeDiagonalRank:hist.findIndex(x=>x>0),modFourFreeDiagonalRank:incumbent,
    competitiveParityDiagonals:coverage,classes};
}
console.log(JSON.stringify(main(),null,2));
