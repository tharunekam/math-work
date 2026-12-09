'use strict';
const Z=[0n,0n],q=(a,b=0)=>[BigInt(a),BigInt(b)],add=(a,b)=>[a[0]+b[0],a[1]+b[1]],neg=a=>[-a[0],-a[1]],mul=(a,b)=>[a[0]*b[0]+a[1]*b[1],a[0]*b[1]+a[1]*b[0]+a[1]*b[1]],con=a=>[a[0]+a[1],-a[1]],nz=a=>!!(a[0]||a[1]),integer=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){const d=a%b;a=b;b=d;}return a;};
const trim=p=>{while(p.length&&!nz(p.at(-1)))p.pop();return p;},plus=(p,r)=>trim(Array.from({length:Math.max(p.length,r.length)},(_,i)=>add(p[i]||Z,r[i]||Z))),minus=(p,r)=>plus(p,r.map(neg)),sc=(p,v)=>trim(p.map(x=>mul(x,v))),times=(p,r)=>{if(!p.length||!r.length)return [];const a=Array.from({length:p.length+r.length-1},()=>Z);for(let i=0;i<p.length;i++)for(let j=0;j<r.length;j++)a[i+j]=add(a[i+j],mul(p[i],r[j]));return trim(a);};
function prime(p){if(!p.length)return [];const t=sc(p,con(p.at(-1))),g=t.flat().reduce(integer,0n);return t.map(v=>[v[0]/g,v[1]/g]);}
function rem(a,b){let f=a;while(f.length>=b.length){const j=f.length-b.length;f=prime(minus(sc(f,b.at(-1)),[...Array(j).fill(Z),...sc(b,f.at(-1))]));}return f;}
function gcd(a,b){let x=prime(a),y=prime(b);while(y.length){const z=rem(x,y);x=y;y=z;}return x;}
function quotient(a,b){if(!b.length)throw Error('division');let f=a,r=[];while(f.length>=b.length){const h=f.length-b.length,v=f.at(-1),c=b.at(-1);r=plus(sc(r,c),[...Array(h).fill(Z),v]);f=minus(sc(f,c),[...Array(h).fill(Z),...sc(b,v)]);}if(f.length)throw Error('nonzero remainder');return prime(r);}
function key(p){return prime(p).map(v=>v.join(',')).join('|');}
function run(){const phi=q(0,1),P=q(-1,1),Q=q(0,-1),T=[q(2),P,Q,Q,P],U=[Z,q(1),P,neg(P),q(-1)],one=[q(1)],s=[Z,q(1)],s2=times(s,s),raw=[ [q(3,-1)],[q(2,1)],sc(s2,q(3,-1)),sc(s2,q(2,1)),...T.slice(0,3).map(v=>plus(plus(one,s2),sc(s,v))) ];
 const avoid=[s,minus(s,one)];for(let i=0;i<7;i++)for(let j=0;j<i;j++)avoid.push(minus(raw[i],raw[j]));
 function clean(p){let f=prime(p);if(f.length<=1)return f;for(const h of avoid){if(f.length<=1)break;for(;;){const g=gcd(f,h);if(g.length<=1)break;f=quotient(f,g);if(f.length<=1)break;}}return f;}
 const good=[],finite={},stats={anchors:0,commons:0,normGeneric:0,offAxisAnchorWords:0};
 for(const a of [1,2]){const L=add(q(2),neg(T[a])),M=add(q(4),neg(mul(T[a],T[a]))),delta=mul(q(2),L),R=U.map(v=>a===1?v:mul(v,phi)),old=raw.map(v=>sc(v,delta));
  for(let ia=0;ia<7;ia++)for(let ib=0;ib<7;ib++)for(let ic=0;ic<=ib;ic++){
   stats.anchors++;const p0=raw[ia],v=raw[ib],w=raw[ic],A=minus(plus(v,w),sc(p0,q(2))),B=minus(v,w),V=plus(sc(minus(p0,one),L),A),F=clean(minus(minus(sc(V,mul(q(4),mul(L,M))),sc(times(A,A),M)),sc(times(B,B),mul(L,L))));
   if(F.length===1)continue;if(!F.length)stats.normGeneric++;
   const proj=T.map((t,j)=>minus(sc(A,t),sc(B,mul(L,R[j])))),D=[...proj.map(H=>minus(plus(sc(V,q(2)),[delta]),H)),...proj.map(H=>plus(plus(sc(V,q(2)),sc(s2,delta)),times(s,H)))];
   const unequal=[];for(let j=0;j<5;j++)for(let i=0;i<j;i++)unequal.push(minus(D[j],D[i]));if(unequal.some(v=>!v.length))continue;let start=F;for(const h of unequal)while(start.length>1){const g=gcd(start,h);if(g.length<=1)break;start=quotient(start,g);}if(start.length===1)continue;stats.offAxisAnchorWords++;const oldDiff=D.map(d=>old.map(v=>minus(d,v)));for(let fresh=0;fresh<10;fresh++)for(let second=fresh;second<10;second++){
    let f=start;for(let j=0;j<10;j++){const fac=[minus(D[j],D[fresh]),minus(D[j],D[second]),...oldDiff[j]];if(fac.some(v=>!v.length))continue;
     if(f.length){const pieces=[];for(const u of fac){const g=gcd(f,u);if(g.length>1)pieces.push(g);}if(!pieces.length){f=one;break;}f=gcd(f,pieces.reduce(times,one));}
     else f=clean(fac.reduce(times,one));if(f.length===1)break;}
    if(f.length===1)continue;
    stats.commons++;for(const h of unequal)while(f.length>1){const g=gcd(f,h);if(g.length<=1)break;f=quotient(f,g);}if(f.length===1)continue;const tag=[a,ia,ib,ic,fresh,second];if(!f.length)good.push(tag);else{const z=key(f);(finite[z]||=[]).push(tag);}
   }
  }
 }return {stats,good,finite};
}
module.exports={run};
if(require.main===module)console.log(JSON.stringify(module.exports.run()));