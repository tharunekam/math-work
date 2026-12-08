'use strict';

// Independently construct the four quadratic stages and compute all rational embeddings.
const certificate = require('./explicit-degree16-coefficients.json');

function verifyGalois(certificate) {
  const abs = x => x < 0n ? -x : x;
  function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a;}
  function normFraction(n,d){if(!d)throw Error('zero denominator');if(!n)return [0n,1n];const g=gcd(n,d)*(d<0n?-1n:1n);return [n/g,d/g];}
  const base={zero:[0n,1n],one:[1n,1n], from:x=>[BigInt(x),1n],isZero:x=>x[0]===0n,
    add:(a,b)=>{if(!a[0])return b;if(!b[0])return a;return normFraction(a[0]*b[1]+a[1]*b[0],a[1]*b[1]);},
    neg:a=>[-a[0],a[1]],mul:(a,b)=>{if(!a[0]||!b[0])return [0n,1n];return normFraction(a[0]*b[0],a[1]*b[1]);}};
  function extension(F,poly){
    const n=poly.length,zero=()=>Array(n).fill(F.zero),of=a=>{const v=zero();v[0]=a;return v;};
    return {zero:zero(),one:of(F.one),from:x=>of(F.from(x)),of,
      isZero:a=>a.every(F.isZero),add:(a,b)=>a.map((x,i)=>F.add(x,b[i])),neg:a=>a.map(F.neg),
      mul:(a,b)=>{const v=Array(2*n-1).fill(F.zero);
        for(let i=0;i<n;i++)if(!F.isZero(a[i]))for(let j=0;j<n;j++)if(!F.isZero(b[j]))v[i+j]=F.add(v[i+j],F.mul(a[i],b[j]));
        for(let i=2*n-2;i>=n;i--)if(!F.isZero(v[i]))for(let j=0;j<n;j++)if(!F.isZero(poly[j]))v[i-n+j]=F.add(v[i-n+j],F.neg(F.mul(v[i],poly[j])));return v.slice(0,n);}};
  }
  const T=extension(base,[base.from(17),base.zero]);
  const tval=tr=>[normFraction(BigInt(tr[0]),BigInt(tr[2])),normFraction(BigInt(tr[1]),BigInt(tr[2]))];
  const delta=tval(certificate.w2[0]);
  const W=extension(T,[T.neg(delta),T.zero]);const wval=z=>z.map(tval);
  const monic=Array.from({length:4},(_,i)=>wval(certificate['poly'+i]));
  const E=extension(W,monic),z=[W.zero,W.one,W.zero,W.zero],co=n=>E.of(wval(certificate[n]));
  const evaluate=(pref,a)=>[0,1,2,3].reduceRight((s,i)=>E.add(E.mul(s,a),co(pref+i)),E.zero);
  const xs=[z];for(let j=1;j<4;j++)xs.push(evaluate('shift',xs.at(-1)));
  const closes=E.isZero(E.add(evaluate('shift',xs[3]),E.neg(z)));if(!closes)throw Error('Galois 4-cycle');
  for(let i=0;i<4;i++) {
    let val=E.one;for(let j=3;j>=0;j--)val=E.add(E.mul(val,xs[i]),E.of(monic[j]));
    if(!E.isZero(val))throw Error('conjugate outside minimal quartic');
    for(let j=0;j<i;j++)if(E.isZero(E.add(xs[i],E.neg(xs[j]))))throw Error('short quartic orbit');
  }
  // Give the cyclic quartic a quadratic tower and enumerate its rational embeddings.
  function isqrt(n){if(n<0n)return null;if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const y=(x+n/x)/2n;if(y>=x)return x*x===n?x:null;x=y;}}
  base.inv=a=>normFraction(a[1],a[0]);
  base.sqrt=a=>{const p=isqrt(a[0]),q=isqrt(a[1]);return p===null||q===null?null:[p,q];};
  function configure(K,F,d){
    const sub=(x,y)=>F.add(x,F.neg(y)),sq=x=>F.mul(x,x);
    K.inv=z=>{const n=F.inv(sub(sq(z[0]),F.mul(d,sq(z[1]))));return [F.mul(z[0],n),F.neg(F.mul(z[1],n))];};
    K.sqrt=z=>{
      if(F.isZero(z[1])){let a=F.sqrt(z[0]);if(a!==null)return [a,F.zero];a=F.sqrt(F.mul(z[0],F.inv(d)));return a===null?null:[F.zero,a];}
      const n=F.sqrt(sub(sq(z[0]),F.mul(d,sq(z[1]))));if(n===null)return null;
      const half=F.inv(F.from(2));
      for(const g of [n,F.neg(n)]){
        const a=F.sqrt(F.mul(F.add(z[0],g),half));if(a!==null&&!F.isZero(a)){
          const b=F.mul(F.mul(z[1],half),F.inv(a)),v=[a,b];if(!K.isZero(K.add(K.mul(v,v),K.neg(z))))throw Error('square check failed');return v;
        }
      }
      return null;
    };
  }
  configure(T,base,base.from(-17));configure(W,T,delta);
  const sub=(F,a,b)=>F.add(a,F.neg(b));
  const s=sub(E,E.add(xs[0],xs[2]),E.add(xs[1],xs[3]));
  const h=sub(E,xs[0],xs[2]);
  const s2=E.mul(s,s),h2=E.mul(h,h);
  if(!s2.slice(1).every(W.isZero)||W.isZero(s2[0]))throw Error('resolvent');
  const beta=s2[0],X=extension(W,[W.neg(beta),W.zero]);configure(X,W,beta);
  const j=s.findIndex((a,i)=>i>0&&!W.isZero(a)),b=W.mul(h2[j],W.inv(s[j]));
  const a=sub(W,h2[0],W.mul(b,s[0])),gamma=[a,b];
  if(!E.isZero(sub(E,h2,E.add(E.of(a),E.mul(E.of(b),s)))))throw Error('trace coefficient');
  if(W.sqrt(beta)!==null||X.sqrt(gamma)!==null)throw Error('reducible quadratic stage');
  const Y=extension(X,[X.neg(gamma),X.zero]);configure(Y,X,gamma);
  const liftQ=q=>Y.of(X.of(W.of(T.of(q))));
  const liftT=x=>Y.of(X.of(W.of(x))),liftW=x=>Y.of(X.of(x)),liftX=x=>Y.of(x);
  const genT=[base.zero,base.one],genW=[T.zero,T.one],genS=[W.zero,W.one],genH=[X.zero,X.one];
  const t=liftT(genT),w=liftW(genW),sr=liftX(genS),hr=genH;
  const canonical=[t,w,sr,hr], apply=(g,x)=>{
    const image=(v,i)=>i<0?liftQ(v):Y.add(image(v[0],i-1),Y.mul(g[i],image(v[1],i-1)));
    return image(x,3);
  };
  const imgs=[];
  for(const ti of [t,Y.neg(t)]){const f=[ti,w,sr,hr],wr=Y.sqrt(apply(f,liftT(delta)));if(wr===null)continue;
    for(const wi of [wr,Y.neg(wr)]){f[1]=wi;const si=Y.sqrt(apply(f,liftW(beta)));if(si===null)continue;
      for(const si0 of [si,Y.neg(si)]){f[2]=si0;const hi=Y.sqrt(apply(f,liftX(gamma)));if(hi===null)continue;
        for(const h0 of [hi,Y.neg(hi)])imgs.push([ti,wi,si0,h0]);
      }
    }
  }
  const dump=x=>JSON.stringify(x,(_,v)=>typeof v==='bigint'?v.toString():v),indices=new Map(imgs.map((z,i)=>[dump(z),i]));
  if(indices.size!==16)throw Error('expected sixteen embeddings, got '+indices.size);
  const table=imgs.map(g=>imgs.map(k=>{const idx=indices.get(dump(k.map(x=>apply(g,x))));if(idx===undefined)throw Error('nonclosed multiplication');return idx;}));
  const id=indices.get(dump(canonical)),orders=table.map((r,j)=>{let v=id;for(let i=1;i<17;i++){v=r[v];if(v===id)return i;}throw Error('order');});
  const center=table.map((r,i)=>r.every((v,j)=>v===table[j][i])?i:-1).filter(i=>i>=0);
  const u=Y.mul(w,liftT(T.mul(T.from(13035),T.inv([base.from(5593),base.from(271)]))));
  const sign=(g,x)=>Y.isZero(sub(Y,apply(g,x),x))?1:Y.isZero(Y.add(apply(g,x),x))?-1:0;
  const rot=orders.indexOf(8), powers=[id];for(let i=1;i<8;i++)powers.push(table[rot][powers.at(-1)]);
  const flip=orders.findIndex((o,i)=>o===2&&!powers.includes(i)&&table[i][table[rot][i]]===powers[7]);
  if(flip===-1)throw Error('Dihedral presentation');
  const signs=imgs.map(g=>[sign(g,t),sign(g,u),sign(g,Y.mul(t,u))]);
  return {degree:16,number_of_automorphisms:indices.size,normal:true,galois_group:'dihedral group of order 16',quadratic_tower:{t_square:'-17',u_square:'-33',s_square_over_Q_t_w:beta,h_square_over_Q_t_w_s:gamma},identity:id,orders,center,dihedral_generators:{rotation:rot,reflection:flip,rotation_powers:powers},actions_on_t_u_tu:signs,multiplication:table};
}

const result = verifyGalois(certificate);
console.log(JSON.stringify(result, (_,v)=>typeof v==='bigint'?v.toString():v,2));
