import {realCyclotomic} from '../../certificates/fourteen-core-through-24/polygon-real.mjs';
function weakHost(n,realCyclotomic){
 if(n!==10&&n!==11)throw Error('weak host must be 10 or 11');
 const axis=n===10?1:0, js=Array.from({length:n},(_,j)=>j).filter(j=>n===10||j!==0);
 const {P,ct,add,sub,mul}=realCyclotomic(n),angles=[...new Map(js.map(j=>{const a=ct(axis-2*j);return [a.join(','),a]})).values()];
 const old=Array.from({length:5},(_,i)=>sub([2],ct(2*(i+1))));
 if(angles.length!==5)throw Error('five projection levels required');
 const nonzero=[...old,...angles.flatMap((x,i)=>angles.slice(0,i).map(y=>sub(x,y))),...old.flatMap((x,i)=>old.slice(0,i).map(y=>sub(x,y))),...old.map(x=>sub(x,[1]))];
 for(const c of angles)for(const L of old){
  nonzero.push(sub(mul(c,c),mul([4],sub([1],L))));
  for(const d of angles)if(c!==d)for(const M of [...old,[]]){
   const X=sub(M,L),Y=sub(c,d),YY=mul(Y,Y);
   nonzero.push(sub(add(mul(X,X),mul(YY,sub([1],L))),mul(c,mul(X,Y))));
  }
 }
 const prime=k=>{for(let i=2;i*i<=k;i++)if(k%i===0)return false;return k>1};
 function field(p,eta) {
  const m=x=>(x%p+p)%p, pw=(a,b)=>{let r=1;for(;b;b>>=1,a=m(a*a))if(b&1)r=m(r*a);return r;};
  const s=pw(eta,(p-1)/(2*n));if(pw(s,n)!==p-1||Array.from({length:2*n-1},(_,i)=>i+1).some(i=>pw(s,i)===1))return;
  const trig=m(s+pw(s,p-2));
  const ev=a=>{let t=0;for(let i=a.length-1;i>=0;i--)t=m(t*trig+a[i]);return t;};
  if(ev(P)||nonzero.some(a=>a.length&&!ev(a)))return;
  const C=angles.map(ev),L=old.map(ev),d=Array.from({length:p},(_,i)=>i).find(k=>k&&pw(k,(p-1)/2)===p-1);
  const pack=(a,b)=>m(a)+p*m(b),Fadd=(a,b)=>pack(a%p+b%p,(a/p|0)+(b/p|0)),Fsub=(a,b)=>pack(a%p-b%p,(a/p|0)-(b/p|0));
  const Fmul=(a,b)=>{const x=a%p,y=a/p|0,u=b%p,v=b/p|0;return pack(x*u+d*y*v,x*v+y*u);};
  const sqrt=new Map();for(let x=0;x<p;x++)sqrt.set(m(x*x),x);
  const inv2=(p+1)/2;
  const pins=js.map(j=>[pw(s,2*j),pw(s,2*n-2*j)]),rows=[];
  for(let k=0;k<C.length;k++)for(let l=0;l<L.length;l++){
   const h=m(C[k]**2-4*(1-L[l])),rt=sqrt.has(h)?sqrt.get(h):p*sqrt.get(m(h*pw(d,p-2)));
   if(Fmul(rt,rt)!==h)throw Error('quadratic residue');
   for(const R of new Set([Fmul(Fadd(C[k],rt),inv2),Fmul(Fsub(C[k],rt),inv2)])){
    if(!R)continue;
    const all=new Set(L);for(const v of C)all.add(Fadd(L[l],Fmul(R,m(C[k]-v))));
    if(all.size!==9||all.has(0))continue;
    const labels=[...all],good=new Map(),oldpins=new Set(pins.map(q=>q.join(',')));
    const [a,b,c]=pins,A=m(b[1]-a[1]),B=m(b[0]-a[0]),D=m(c[1]-a[1]),E=m(c[0]-a[0]),det=m(A*E-B*D);
    if(!det)throw Error('singular frame');const idet=pw(det,p-2);
    const dist=(a,b)=>Fmul(Fsub(a[0],b[0]),Fsub(a[1],b[1]));
    for(const f of labels)for(const g of labels)for(const h of labels){
     const u=Fsub(f,g),v=Fsub(f,h);
     const pt=[Fmul(Fsub(Fmul(E,u),Fmul(B,v)),idet),Fmul(Fsub(Fmul(A,v),Fmul(D,u)),idet)];
     if(oldpins.has(pt.join(','))||!pins.every(q=>all.has(dist(pt,q))))continue;
     good.set(pt.join(','),pt);
    }
    const sites=[...good.values()],adj=sites.map((a,i)=>sites.map((b,j)=>i<j&&all.has(dist(a,b))));
    let best=0;
    function walk(avail,ct){best=Math.max(ct,best);for(let i=0;i<avail.length;i++)if(ct+avail.length-i>best){
      const u=avail[i];walk(avail.slice(i+1).filter(v=>adj[u][v]),ct+1);
    }}
    walk(sites.map((_,i)=>i),0);
    rows.push({level:k,old:l,root:R,spectrum:labels,exterior:sites.length,clique:best});
   }
  }
  return {n,p,primitive2n:s,baseRoot:trig,nonsquare:d,rows};
 }
 for(let p=3001;p<=20000;p++)if((p-1)%(2*n)===0&&prime(p))for(let eta=2;eta<100;eta++){
  const r=field(p,eta);if(r)return r;
 }
 throw Error('no good splitting prime');
}

const rows=[10,11].map(n=>weakHost(n,realCyclotomic));
if(rows.some(r=>r.rows.some(c=>c.clique>=9)))throw Error('weak cell reaches order nineteen');
console.log(JSON.stringify(rows,null,2));
