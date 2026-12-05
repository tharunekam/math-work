'use strict';
// Exhaust all multipliers, comparing the exact pencil/Kloosterman prediction
// against direct cyclic intersections of actual unordered Bose pair labels.
function extension(m,mod) {
  const q=1<<m, mask=q-1, tab=new Uint16Array(q*q), inv=new Uint16Array(q);
  for(let a=0;a<q;a++) for(let b=0;b<q;b++) {
    let x=a,y=b,z=0;
    while(y) {if(y&1) z^=x;y>>=1;x<<=1;if(x&q) x^=mod;}
    tab[a*q+b]=z;if(z===1) inv[a]=b;
  }
  const f=(a,b)=>tab[a*q+b], div=(a,b)=>f(a,inv[b]);
  let poly;
  outer: for(let c=0;c<q;c++) for(let b=0;b<q;b++) for(let a=1;a<q;a++) {
    let root=false;
    for(let x=0;x<q;x++) if((f(f(x,x),x)^f(c,f(x,x))^f(b,x)^a)===0) {root=true;break;}
    if(!root) {poly=[a,b,c];break outer;}
  }
  const coord=(x,k)=>(x>>(m*k))&mask;
  const scale=(x,c)=>f(coord(x,0),c)|(f(coord(x,1),c)<<m)|(f(coord(x,2),c)<<(2*m));
  function mul(x,y) {
    const v=[0,0,0,0,0];
    for(let i=0;i<3;i++) for(let j=0;j<3;j++) v[i+j]^=f(coord(x,i),coord(y,j));
    for(let k=4;k>=3;k--) for(let j=0;j<3;j++) v[k-3+j]^=f(v[k],poly[j]);
    return v[0]|(v[1]<<m)|(v[2]<<(2*m));
  }
  function pow(x,k) {
    let y=1;
    while(k) {if(k%2) y=mul(x,y);x=mul(x,x);k=Math.floor(k/2);}
    return y;
  }
  const N=q**3-1,fac=[];let n=N;
  for(let p=2;p*p<=n;p++) if(n%p===0) {
    fac.push(p);while(n%p===0) n/=p;
  }
  if(n>1) fac.push(n);
  let g=2;while(fac.some(p=>pow(g,N/p)===1)) g++;
  const exp=new Int32Array(N), log=new Int32Array(N+1);
  let u=1;for(let k=0;k<N;k++) {exp[k]=u;log[u]=k;u=mul(u,g);}
  const psi=[],sqrt=[];
  for(let a=0;a<q;a++) {
    let x=a,tr=0;
    for(let i=0;i<m;i++) {tr^=x;x=f(x,x);}
    if(tr>1) throw Error('invalid trace');
    psi[a]=tr?-1:1; sqrt[f(a,a)]=a;
  }
  return {q,N,exp,log,mul,f,div,coord,scale,sqrt,psi};
}
let fields=0,shifts=0,elliptic=0,half=0,quarter=0,comparisons=0;
for(const [m,mod] of [[1,3],[2,7],[3,11],[4,19],[5,37],[6,67]]) {
  const {q,N,exp,log,mul,f,div,coord,scale,sqrt,psi}=extension(m,mod);
  const kl=new Int16Array(q);
  for(let d=1;d<q;d++) for(let y=1;y<q;y++) kl[d]+=psi[y^div(d,y)];
  const labels=Array.from({length:q},(_,x)=>log[q^x]);
  const old=new Uint8Array(N), counts=new Int32Array(N),pair=[];
  for(const x of labels) for(const y of labels) old[(x-y+N)%N]=1;
  for(let i=0;i<q;i++) for(let j=i;j<q;j++) pair.push((labels[i]+labels[j])%N);
  for(const x of pair) for(const y of pair) counts[(x-y+N)%N]++;
  comparisons+=pair.length**2;
  let nHalf=0,nQuarter=0,nGeneric=0;
  function traceTest(s0,s1,p0,p1) {
    if(!s1) {
      if(!s0) return {all:true};
      return {pole:q,at:t=>div(p0^f(p1,t),f(s0,s0))};
    }
    const a=div(p1,s1), k=a^sqrt[p0^f(a,s0)];
    if(!k) throw Error('common-factor line among nongaps');
    return {pole:div(s0,s1),at:t=>t===q?0:div(k,s0^f(s1,t))};
  }
  for(let h=1;h<N;h++) {
    const l=exp[h]; let expected;
    if(l<q) expected=0;
    else if(old[h]) expected=q;
    else {
      const ls=mul(l,q), l0=mul(l,q*q), A=coord(l,2), B=coord(ls,2), v=1^coord(l0,2);
      let s0,s1,p0,p1;
      if(A) {s0=0;s1=1;p0=div(v,A);p1=div(B,A);}
      else {s0=div(v,B);s1=0;p0=0;p1=1;}
      const b0=l0^scale(ls,s0)^scale(l,p0), b1=scale(ls,s1)^scale(l,p1);
      if(coord(b0,2)!==1||coord(b1,2)!==0) throw Error('bad monic pencil');
      const u=traceTest(s0,s1,p0,p1), w=traceTest(coord(b0,1),coord(b1,1),coord(b0,0),coord(b1,0));
      if(u.all||w.all) {expected=q/2;nHalf++;}
      else if(u.pole===w.pole) {expected=q/4;nQuarter++;}
      else {
        const c1=u.at(w.pole),c2=w.at(u.pole);
        let t=0;while(t===u.pole||t===w.pole)t++;
        const d=f(u.at(t)^c1,w.at(t)^c2);
        if(!d) throw Error('lost simple pole');
        expected=(q-1+psi[c1]+psi[c2]+psi[c1]*psi[c2]*kl[d])/4;
        nGeneric++;
      }
    }
    if(counts[h]!==expected) throw Error(JSON.stringify({q,h,expected,actual:counts[h]}));
    shifts++;
  }
  if(nHalf!==2*(q-1)||nQuarter!==(q-1)*(q-2)||nGeneric!==q*(q-1)**2) throw Error('class sizes');
  fields++;half+=nHalf;quarter+=nQuarter;elliptic+=nGeneric;
}
console.log(JSON.stringify({fields,shifts,elliptic,half,quarter,pairComparisons:comparisons}));
