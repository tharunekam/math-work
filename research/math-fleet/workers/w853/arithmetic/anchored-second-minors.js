'use strict';
// All second deletions containing a specified row and column, in one path sweep.
function anchored(n, anchorRow, anchorCol, accept=()=>true) {
  if(!Number.isInteger(n)||n<2||![anchorRow,anchorCol].every(i=>Number.isInteger(i)&&i>=0&&i<n))
    throw Error('invalid order or anchor');
  const ep=[];
  for(let i=0;i<n;i++){if(i!==anchorRow)ep.push([i,1]);if(i!==anchorCol)ep.push([i,-1]);}
  const m=ep.length,base=n+2,encode=(r,a,b)=>(r*base+a)*base+b;
  const balance=[0],rowLeft=[n-1],colLeft=[n-1];
  for(const [,s] of ep){let j=balance.length-1;balance.push(balance[j]+s);
    rowLeft.push(rowLeft[j]-(s===1));colLeft.push(colLeft[j]-(s===-1));}
  const memo=Array.from({length:m},()=>new Map());
  function children(stage,b0,r,a,b,emit) {
    const [pos,s]=ep[stage],x=BigInt(pos),c=r-b0;
    if(s===1){
      emit(r+1,a+1,b,1n);if(x)emit(r+1,a,b,-x);
      if(b&&x)emit(r,a,b-1,BigInt(b)*x);if(c>b)emit(r,a,b,BigInt(c-b));
    }else{
      emit(r,a,b+1,1n);if(x)emit(r,a,b,-x);
      if(a&&x)emit(r-1,a-1,b,BigInt(a)*x);if(r>a)emit(r-1,a,b,BigInt(r-a));
    }
  }
  function suffix(stage,r,a,b){
    const c=r-balance[stage];
    if(a<0||a>r||b<0||b>c||r>colLeft[stage]||c>rowLeft[stage])return 0n;
    if(stage===m)return 1n;
    const k=encode(r,a,b),cache=memo[stage];
    if(cache.has(k))return cache.get(k);
    let value=0n;children(stage,balance[stage],r,a,b,(u,v,w,t)=>{value+=t*suffix(stage+1,u,v,w);});
    cache.set(k,value);return value;
  }
  function unpack(k){const b=k%base,ra=(k-b)/base,a=ra%base;return [(ra-a)/base,a,b];}
  function advance(states,stage,defect){
    const next=new Map(),b0=balance[stage]+defect,newBalance=balance[stage+1]+defect;
    for(const [k,z] of states)if(z){const [r,a,b]=unpack(k);children(stage,b0,r,a,b,(u,v,w,t)=>{
      if(u>colLeft[stage+1]||u-newBalance>rowLeft[stage+1])return;
      const key=encode(u,v,w);next.set(key,(next.get(key)||0n)+t*z);});}
    return next;
  }
  const P=suffix(0,0,0,0),C=Array.from({length:n},()=>Array(n));
  let prefix=new Map([[0,1n]]);
  for(let i=0;i<m;i++){
    const [x,s]=ep[i];let missing=prefix;
    for(let j=i+1;j<m;j++){
      const [y,t]=ep[j];
      if(s+t===0){const r=s===1?x:y,c=s===1?y:x;
        if(accept(r,c)){let total=0n;
          for(const [k,z] of missing)if(z){const [u,v,w]=unpack(k);total+=z*suffix(j+1,u,v,w);}
          C[r][c]=total;}}
      if(j+1<m)missing=advance(missing,j,-s);
    }
    if(i+1<m)prefix=advance(prefix,i,0);
  }
  return {P,C};
}
module.exports={anchored};
