// Exact folded-power evaluation for cubic twists on full binary fields.
function multiply(a,b,modulus,q) {
  let c=0;
  while(b){if(b&1)c^=a; b>>>=1;a<<=1;if(a&q)a^=modulus;}
  return c;
}
function polynomialRemainder(a,b){
  const d=31-Math.clz32(b);
  while(a && 31-Math.clz32(a)>=d)a^=b<<(31-Math.clz32(a)-d);
  return a;
}
function gcd(a,b){while(b){const r=polynomialRemainder(a,b);a=b;b=r;}return a;}
function field(m){
  const q=2**m,N=q-1;
  let mod;
  for(let low=3;low<q;low+=2){
    const p=q|low;let x=2,ok=true;
    for(let i=1;i<=m;i++){x=multiply(x,x,p,q);if(i<=m/2&&gcd(x^2,p)!==1){ok=false;break;}}
    if(ok&&x===2){mod=p;break;}
  }
  const log=new Uint32Array(q),exp=new Uint32Array(2*N);
  for(let g=2;g<q;g++){
    let x=1,i=0;
    do {log[x]=i;exp[i]=exp[i+N]=x;i++;x=multiply(x,g,mod,q);}while(x!==1&&i<N);
    if(x===1&&i===N)return {q,mod,inv:x=>exp[N-log[x]],mul:(x,y)=>x&&y?exp[log[x]+log[y]]:0};
  }
  throw Error('No generator');
}
function certify(m){
  const {q,mod,mul,inv}=field(m);
  const root=new Int32Array(q).fill(-1);
  for(let x=0;x<q;x++)root[mul(x,x)^x]=x;
  let eta=1;while(root[eta]>=0)eta++;
  function tmul(x,y){
    const p=mul(x[1],y[1]),low=mul(x[0],y[0]);
    return [low^mul(eta,p),mul(x[0]^x[1],y[0]^y[1])^low];
  }
  function power(x,t){
    let u=[1,0];
    for(let i=0;i<t;i++)u=tmul(tmul(u,u),x);
    return u;
  }
  let tests=[];
  for(let t=3;t<=2*m-2;t++){
    const seen=new Uint32Array(q);let pair;
    for(let z=1;z<q;z++){
      let s=0,a=z;
      for(let j=0;j<t;j++){s^=a;a=mul(a,a);}
      const b=mul(s,inv(z));
      if(seen[b]){pair=[b,seen[b],z];break;}
      seen[b]=z;
    }
    if(!pair)throw Error('no collision at '+m+','+t);
    const [b,z,w]=pair,points=[];
    for(const tag of [z,w,z^w]){
      const upper=root[tag]<0?1:0,lower=root[tag^(upper?eta:0)];
      const x=[lower,upper],y=[lower^1,upper];points.push(x,y);
      const u=power(x,t),v=power(y,t);
      if((u[0]^v[0])!==b||u[1]!==v[1])throw Error('differential mismatch');
    }
    if(new Set(points.map(x=>x.join(','))).size!==6)throw Error('duplicate field point');
    tests.push({t,b,tags:[z,w,z^w],points});
  }
  return {m,low:q^mod,eta,tests};
}
const rows=Array.from({length:16},(_,i)=>certify(i+3));
console.log(JSON.stringify(rows));
