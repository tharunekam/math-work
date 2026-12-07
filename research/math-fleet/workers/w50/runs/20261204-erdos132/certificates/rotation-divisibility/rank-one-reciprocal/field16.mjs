// The fixed field representation is F2[t]/(t^4+t+1).
function mul(x,y) {
  let z=0;
  while(y) {
    if(y&1)z^=x;
    y>>=1; x<<=1;
    if(x&16)x^=19;
  }
  return z;
}
function pow(x,k) {
  let v=1;
  while(k) {
    if(k&1)v=mul(v,x);
    x=mul(x,x);k>>=1;
  }
  return v;
}
function order(x) {
  for(let k=1;k<=15;k++)if(pow(x,k)===1)return k;
  throw Error('nonunit');
}
function audit() {
  const out=[];
  for(const [b,c] of [[0,1],[1,0]]) {
    const rows=[];
    for(let a=1;a<16;a++) {
      const tau=a^pow(a,14);
      const h=pow(tau,2)^(b?tau:0)^c;
      if((1^mul(pow(tau,2),h))===0)rows.push({a,tau,order:order(a)});
    }
    const expected=b?15:5;
    if(rows.length!==(b?8:4)||rows.some(r=>r.order!==expected))throw Error('unexpected factor');
    out.push({b,c,rows});
  }
  return out;
}
console.log(JSON.stringify(audit(),null,2));
