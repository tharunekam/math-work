"use strict";

function pc(x){let n=0;while(x){n++;x&=x-1;}return n;}
function bits(n){return Array.from({length:n},(_,i)=>i);}
function permutations(a){if(!a.length)return [[]];return a.flatMap((v,i)=>permutations(a.filter((_,j)=>j!==i)).map(w=>[v,...w]));}
function gf2Rank(input,n){
  const rows=input.slice();let r=0;
  for(let j=0;j<n;++j){
    let i=r;while(i<rows.length&&!(rows[i]&(1<<j)))++i;
    if(i===rows.length)continue;
    [rows[i],rows[r]]=[rows[r],rows[i]];
    for(i=r+1;i<rows.length;++i)if(rows[i]&(1<<j))rows[i]^=rows[r];
    ++r;
  }
  return r;
}

function localRank(A){
  const n=A.length;let i=0;
  while(i<n){
    let p=i;while(p<n&&!(A[p][p]&1))++p;
    function swap(a,b){
      if(a===b)return;
      [A[a],A[b]]=[A[b],A[a]];
      for(const row of A)[row[a],row[b]]=[row[b],row[a]];
    }
    if(p<n){
      swap(i,p);
      const inv=A[i][i];
      for(let j=i+1;j<n;++j)for(let k=j;k<n;++k)
        A[k][j]=A[j][k]=(A[j][k]-A[j][i]*inv*A[i][k])&3;
      ++i;continue;
    }
    let u=-1,v=-1;
    for(let j=i;j<n&&u<0;++j)for(let k=j+1;k<n;++k)if(A[j][k]&1){u=j;v=k;break;}
    if(u<0){
      return i+gf2Rank(A.slice(i).map(row=>row.slice(i).reduce((s,t,j)=>s|((t>>1)<<j),0)),n-i);
    }
    swap(i,u);swap(i+1,v);
    const a=A[i][i],b=A[i][i+1],c=A[i+1][i+1],inv=(a*c-b*b)&3;
    for(let j=i+2;j<n;++j)for(let k=j;k<n;++k){
      const p=A[j][i],q=A[j][i+1],r=A[i][k],s=A[i+1][k];
      A[k][j]=A[j][k]=(A[j][k]-inv*(p*(c*r-b*s)+q*(a*s-b*r)))&3;
    }
    i+=2;
  }
  return n;
}

function graphCost(rows){
  const n=rows.length,B=1<<n;
  let binary=n,precision=n,witness=0,checked=0;
  for(let d=0;d<B;++d){
    const A=rows.map((row,i)=>row|(((d>>i)&1)<<i)),r=gf2Rank(A,n),K=[];
    binary=Math.min(binary,r);
    for(let x=1;x<B;++x){
      if(A.some(row=>pc(row&x)%2))continue;
      if(gf2Rank([...K,x],n)>K.length)K.push(x);
    }
    if(K.length!==n-r)throw Error("radical dimension");
    const base=K.map(x=>K.reduce((m,y,j)=>{
      let val=0;for(let i=0;i<n;++i)if(x&(1<<i))val+=pc(A[i]&y);
      if(val%2)throw Error("nonintegral pairing");
      return m|(((val>>1)&1)<<j);
    },0));
    const coordinates=bits(n).map(i=>K.reduce((m,x,j)=>m|(((x>>i)&1)<<j),0));
    let beta=base.slice(),prev=0;
    for(let j=0;j<B;++j){
      const t=j^(j>>1);
      if(j){const bit=31-Math.clz32(prev^t),v=coordinates[bit];
        for(let k=0;k<K.length;++k)if(v&(1<<k))beta[k]^=v;}
      prev=t;
      const viaRadical=r+gf2Rank(beta,K.length);
      const M=bits(n).map(i=>bits(n).map(k=>i===k?((d>>i)&1)+2*((t>>i)&1):(rows[i]>>k)&1));
      const viaSchur=localRank(M);
      if(viaRadical!==viaSchur)throw Error(JSON.stringify({rows,d,t,viaRadical,viaSchur}));
      if(viaRadical<precision){precision=viaRadical;witness=d+B*t;}
      ++checked;
    }
  }
  return {binary,precision,witness,checked};
}

function census(n){
  const P=[];for(let i=0;i<n;++i)for(let j=i+1;j<n;++j)P.push([i,j]);
  const perms=permutations(bits(n)).map(w=>P.map(([i,j])=>P.findIndex(([u,v])=>(u===w[i]&&v===w[j])||(v===w[i]&&u===w[j]))));
  const seen=new Uint8Array(1<<P.length),stat={},obstructions=[];let num=0,all=0,checked=0;
  for(let mask=0;mask<seen.length;++mask){
    if(seen[mask])continue;
    const orbit=new Set(perms.map(f=>f.reduce((m,k,i)=>m|(((mask>>i)&1)<<k),0)));
    for(const g of orbit)seen[g]=1;
    const rows=bits(n).map(()=>0);
    P.forEach(([i,j],t)=>{if(mask&(1<<t)){rows[i]|=1<<j;rows[j]|=1<<i;}});
    const {binary,precision,witness,checked:q}=graphCost(rows);
    if(precision<binary)throw Error("precision decreased");
    const key=binary+","+precision;stat[key]??={unlabelled:0,labelled:0};
    ++stat[key].unlabelled;stat[key].labelled+=orbit.size;
    ++num;all+=orbit.size;checked+=q;
    if(precision>binary)obstructions.push({mask,orbit:orbit.size,edges:pc(mask),degreeSequence:rows.map(pc).sort((a,b)=>a-b),binary,precision,witness});
  }
  if(all!==seen.length)throw Error("incomplete orbits");
  return {n,unlabelled:num,labelled:all,diagonalsCheckedByBothMethods:checked,stat,obstructions};
}

const cases=[1,2,3,4,5,6].map(census);
console.log(JSON.stringify({order:"lexicographic unordered pairs; bit 0 = (0,1)",cases,
  totalGraphs:cases.reduce((a,b)=>a+b.labelled,0),totalUnlabelled:cases.reduce((a,b)=>a+b.unlabelled,0),
  totalDiagonalComparisons:cases.reduce((a,b)=>a+b.diagonalsCheckedByBothMethods,0)},null,2));
