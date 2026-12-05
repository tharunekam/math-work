'use strict';
// Run with node verify_odd_bose_shift_spectrum.js.
function makeField(q) {
  let coef;
  outer: for(let c=0;c<q;c++) for(let b=0;b<q;b++) for(let a=1;a<q;a++) {
    let root=false;
    for(let x=0;x<q;x++) if((x*x*x-c*x*x-b*x-a)%q===0) {root=true;break;}
    if(!root) {coef=[a,b,c];break outer;}
  }
  function mul(x,y) {
    const x0=x%q,x1=Math.floor(x/q)%q,x2=Math.floor(x/q/q);
    const y0=y%q,y1=Math.floor(y/q)%q,y2=Math.floor(y/q/q);
    const v=[x0*y0,x0*y1+x1*y0,x0*y2+x1*y1+x2*y0,x1*y2+x2*y1,x2*y2];
    for(let k=4;k>=3;k--) for(let j=0;j<3;j++) v[k-3+j]+=v[k]*coef[j];
    return v[0]%q+q*(v[1]%q)+q*q*(v[2]%q);
  }
  function pow(x,n) {
    let z=1;
    while(n>0) {if(n%2===1) z=mul(z,x);x=mul(x,x);n=Math.floor(n/2);}
    return z;
  }
  const N=q**3-1, factors=[];
  let rest=N;
  for(let p=2;p*p<=rest;p++) if(rest%p===0) {
    factors.push(p); while(rest%p===0) rest/=p;
  }
  if(rest>1) factors.push(rest);
  let g=2;
  while(factors.some(p=>pow(g,N/p)===1)) g++;
  const log=new Int32Array(N+1), exp=new Int32Array(N);
  let h=1;
  for(let j=0;j<N;j++) {log[h]=j;exp[j]=h;h=mul(h,g);}
  if(h!==1) throw Error('incomplete generator cycle');
  return {N,log,exp};
}
let state=0x432be91;
function bits(n) {
  const out=[];
  for(let j=0;j<n;j++) {state^=state<<13;state^=state>>>17;state^=state<<5;out.push((state>>>0)&1);}
  return out;
}
function test(q,targetMin,trials,preset) {
  const {N,log}=makeField(q),res=Array.from({length:q},(_,i)=>log[q+i]), old=new Set(res);
  const bitL=i=>i<32?1<<i:0,bitH=i=>i<32?0:1<<(i-32);
  for(let attempt=1;attempt<=trials;attempt++) {
    const sheet=bits(q), x=preset||res.map((e,i)=>e+N*sheet[i]).sort((a,b)=>a-b);
    if(x.length!==q||x.some(y=>!old.has(y%N))) throw Error('bad representatives');
    const l=new Int32Array(6*N),h=new Int32Array(6*N), seen=new Uint8Array(6*N);
    for(let a=0;a<q;a++) for(let b=a;b<q;b++) for(let c=b;c<q;c++) {
      const y=x[a]+x[b]+x[c]; if(seen[y]) throw Error('triple collision');seen[y]=1;
      if(a<b&&b<c){l[y]=bitL(a)|bitL(b)|bitL(c);h[y]=bitH(a)|bitH(b)|bitH(c);}
    }
    const ps=[],pl=[],ph=[];
    for(let a=0;a<q;a++) for(let b=a+1;b<q;b++) {
      ps.push(x[a]+x[b]);pl.push(bitL(a)|bitL(b));ph.push(bitH(a)|bitH(b));
    }
    let ok=true,min=q,max=0,external=0;
    for(let y=0;y<2*N;y++) {
      if(old.has(y%N))continue;
      let ul=0,uh=0,count=0;
      for(let j=0;j<ps.length;j++) {
        const s=y+ps[j],a=l[s],b=h[s];
        if((a||b)&&!(a&pl[j])&&!(b&ph[j])&&!((a|pl[j])&ul)&&!((b|ph[j])&uh)){
          ul|=a|pl[j];uh|=b|ph[j];count++;
        }
      }
      min=Math.min(min,count);max=Math.max(max,count);external++;
      if(count<targetMin){ok=false;break;}
    }
    if(!ok) continue;
    for(const y of x) {
      const twin=y<N?y+N:y-N,a=x.concat(twin), tris=new Set();
      for(let i=0;i<a.length;i++) for(let j=i;j<a.length;j++) for(let k=j;k<a.length;k++) {
        const s=a[i]+a[j]+a[k];if(tris.has(s))throw Error('single twin collision');tris.add(s);
      }
    }
    return {q,N,attempt,minDisjoint:min,maxDisjoint:max,external,points:x};
  }
  throw Error('no lift met the required conservative matching lower bound');
}
const examples=[
  test(23,1,1,[1484,1606,5274,5643,6129,6359,7345,7483,7822,9156,10572,10983,11009,12167,12302,12574,13346,13368,16276,17252,17526,22632,23234]),
  test(41,2,12),test(47,2,7)
];
console.log(JSON.stringify(examples));
