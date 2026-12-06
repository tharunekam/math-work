function isqrt(n) {
  if (n < 0n) throw Error("negative radicand");
  if (n < 2n) return n;
  let y = 1n << BigInt((n.toString(2).length + 1) >> 1);
  for (;;) {
    const z = (y + n / y) >> 1n;
    if (z >= y) return y;
    y = z;
  }
}
function square(n) { const q = isqrt(n); return q*q === n; }
function gcd(a,b) { while (b) [a,b]=[b,a%b]; return a<0n ? -a : a; }
function nGcd(a,b){while(b)[a,b]=[b,a%b];return a}
function sectors(N,qCap,kCap){
  const fields=[];
  let admissible=0,normChecks=0,seedTests=0;
  for(let h=2;h<=N;h++)for(let q=1;q<=qCap;q++){
    if((h*h-1)%q)continue;
    const T=(h*h-1)/q,W=2*h+q;
    const div=nGcd(T,W);
    for(let k=1;k<=Math.min(div,kCap);k++)if(div%k===0){
      const a=T/k,b=a+W/k,r=a*k+h,u=k*q,v=(W*W-4)*k/q;
      if(!Number.isSafeInteger(v)||!Number.isSafeInteger(a*k)||T*q!==h*h-1||W!==2*h+q)throw Error('integer range');
      const cap=Math.max(0,Math.floor((r*u-k*(W-2))/(u*k*(W-2))));
      admissible++;
      let seeds=[];
      for(let j=2;j*j<=1+u*cap;j++){
        if((j*j-1)%u)continue;
        const c=(j*j-1)/u,n=1+c*v;normChecks++;
        if(!Number.isSafeInteger(n))throw Error('square range');
        const root=Math.floor(Math.sqrt(n));
        if(root*root===n)seeds.push(c);
      }
      seedTests+=cap;
      if(seeds.length)fields.push({h,q,k,a,b,r,u,v,cap,seeds});
    }
  }
  return {N,qCap,kCap,admissible,normChecks,seedTests,fields};
}
function mixedCoefficients(row,seeds,rad){
  const {u,v,a,b,W,k}=row,out=new Set();
  for(const seed of seeds.map(BigInt)){
    const p0=isqrt(1n+u*seed),q0=isqrt(1n+v*seed);
    if(p0*p0!==1n+u*seed||q0*q0!==1n+v*seed)throw Error('bad seed');
    if(seed)out.add(seed);
    for(const sign of [-1n,1n]){
      let p=p0,q=q0;
      for(let j=1;j<=rad;j++){
        const P=W*p+sign*(u/k)*q,Q=W*q+sign*(v/k)*p;
        if(P%2n||Q%2n)throw Error('integrality');
        p=P/2n;q=Q/2n;
        const c=(p*p-1n)/u;
        if(1n+u*c!==p*p||1n+v*c!==q*q||c<=0n)throw Error('bad coefficient');
        out.add(c);
      }
    }
  }
  return [...out].sort((a,b)=>a<b?-1:a>b?1:0);
}
function markoffSectors(q,N){
  const K=q*q+4,seedLists=new Map();let interior=0,terminal=0,boundary=0,eligible=0;
  function accept(x,z,W){
    if(W<=q+2||(W-q)%2||x<4||x%2||x>Math.floor(Math.sqrt(W+2)))return;
    const h=(W-q)/2,P=x/2,lhs=W+2-x*x;
    if(lhs<=0||lhs*(W-2)<q*q)return;
    if((h%q)*(h%q)%q!==1%q||(P%q)*(P%q)%q!==1%q)return;
    if(((P%q)*(W%q)-z%q)%q!==0)return;
    const c=(P*P-1)/q;
    if(!Number.isSafeInteger(c)||c<=0)throw Error("positive seed");
    const old=seedLists.get(W);
    if(old){if(!old.includes(c))old.push(c)}else seedLists.set(W,[c]);
    eligible++;
  }
  function visit(a,b,c){
    if(c>N)return;
    accept(a,b,c);if(a!==b)accept(b,a,c);
  }
  function grow(a,b,c){
    interior++;visit(a,b,c);
    const A=[[a,b]];if(b!==a)A.push([b,a]);
    for(const [fixed,removed]of A){
      if(fixed*c>N+removed)continue;
      const w=fixed*c-removed;
      if(!Number.isSafeInteger(w)||w<=c)throw Error("bad Markoff child");
      grow(fixed,c,w);
    }
  }
  for(let m=1;m<=2*q+6;m++){
    visit(2,m,m+q);
    for(let y=m;y<=2*q+6;y++){
      if(m*m+y*y-m*y+1===K)visit(1,m,y);
      if(m<3)continue;
      const rad=m*m*y*y-4*(m*m+y*y-K),sq=Math.floor(Math.sqrt(rad));
      if(rad<0||sq*sq!==rad||(m*y+sq)%2)continue;
      const w=(m*y+sq)/2,small=m*y-w;
      if(w>=y&&small<=1&&w<=N){terminal++;grow(m,y,w)}
    }
  }
  for(let m=3;;m++){
    const w=m*(m+q)-2;
    if(w>N)break;
    if(q%2===1&&m*w>N+m+q)break;
    boundary++;grow(m,m+q,w);
  }
  return {q,N,interior,terminal,boundary,eligible,seedLists};
}function markedRegular(q,sector,rad){
  let total=0,triples=0,regular=0;const rows=[];
  const Q=BigInt(q);
  for(const [w,ss] of sector){
    const W=BigInt(w),h=(W-Q)/2n,a=(h*h-1n)/Q,b=a+W,r=a+h,u=Q,v=(W*W-4n)/Q;
    const row={a,b,k:1n,r,W,u,v};
    const co=mixedCoefficients(row,[0,...ss],rad);total++;
    for(let i=0;i<co.length;i++)for(let j=i+1;j<co.length;j++)for(let l=j+1;l<co.length;l++){
      const A=co[i],B=co[j],C=co[l];triples++;
      if(C<=A+B||(C-B)%A||(C-A)%B)continue;
      const g=gcd(A,B);
      const R=(C-A-B)*g/(A*B),x=[g*u,g*v,R];
      if(R===x[0]||R===x[1])continue;
      const abc=[A/g,B/g,C/g];
      if(!square((1n+R*abc[0])*(1n+R*abc[1])*(1n+R*abc[2]))) throw Error("regular");
      regular++;rows.push({abc:abc.map(String),marks:x.map(String),src:[q,w,i,j,l]});
    }
  }return {total,triples,regular,rows};
}function lowIndexTriples(q,lists,visit){
 const Q=BigInt(q);
 for(const [w,seeds] of lists){const W=BigInt(w),h=(W-Q)/2n,a=(h*h-1n)/Q,b=a+W,u=Q,v=(W*W-4n)/Q;
  const cs=mixedCoefficients({a,b,k:1n,r:a+h,W,u,v},[0,...seeds],1);
  for(let i=0;i<cs.length;i++)for(let j=i+1;j<cs.length;j++)for(let k=j+1;k<cs.length;k++){
    const g=gcd(gcd(cs[i],cs[j]),cs[k]);visit(cs[i]/g,cs[j]/g,cs[k]/g,g*u,g*v);
  }
 }
}
function overlapMarkoff(N,Qcap){
 const bits=new Uint32Array(1<<21),special=new Set(),groups=new Map();
 function hash(a,b,c){
  let z=BigInt.asUintN(64,a*0x9e3779b97f4a7c15n+b*0xb0593d55f77460c7n+c*0x8db409aae40084b7n);
  z=BigInt.asUintN(64,(z^(z>>30n))*0xbf58476d1ce4e5b9n);
  z=BigInt.asUintN(64,(z^(z>>27n))*0x94d049bb133111ebn);z^=z>>31n;
  const x=Number(z&0xffffffffn)>>>0,y=Number(z>>32n)>>>0;
  return [x&0x3ffffff,y&0x3ffffff,(x+y)&0x3ffffff,(x+2*y)&0x3ffffff];
 }
 let n=0;
 for(let pass=0;pass<2;pass++)for(let q=1;q<=Qcap;q++){
  const ls=markoffSectors(q,N).seedLists;
  lowIndexTriples(q,ls,(a,b,c,u,v)=>{
   if(pass===0){
    n++;const h=hash(a,b,c);let hit=true;for(const k of h){
      const mask=1<<(k%32),i=k>>>5;if(!(bits[i]&mask))hit=false;bits[i]|=mask;
    }
    if(hit)special.add([a,b,c].join(','));
   }else{
    const key=[a,b,c].join(',');if(!special.has(key))return;
    const prev=groups.get(key);if(prev){prev.hits++;prev.marks.add(String(u));prev.marks.add(String(v))}
    else groups.set(key,{abc:[a,b,c].map(String),hits:1,marks:new Set([String(u),String(v)])});
   }
  })
 }
 let dups=0,exact=0;const more=[];
 for(const r of groups.values()){if(r.hits>=2){dups++;exact+=r.hits-1}if(r.marks.size>2)more.push({abc:r.abc,hits:r.hits,marks:[...r.marks]})}
 return {N,Qcap,n,unique:n-exact,dupGroups:dups,candidateKeys:special.size,more};
}function periodic(cap,rows){
  const pp=[17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163];
  const table=pp.map(p=>{
    const qr=new Uint8Array(p);for(let i=0;i<p;i++)qr[i*i%p]=1;
    return Array.from({length:p},(_,a)=>{
      const d=new Int32Array(p),z=new Int32Array(p);let v=1;
      for(let b=0;b<p;b++)for(let j=0;j<32;j++){
        v+=a;if(v>=p)v-=p;
        if(v===0)z[b]|=1<<j;else if(!qr[v])d[b]|=1<<j;
      }return [d,z];
    });
  });
  const result=[];let survivors=0;
  for(const row of rows){
    const [a,b,c]=row.abc.map(BigInt),known=new Set(row.marks.map(String));
    const masks=pp.map((p,i)=>{
      const t=table[i],A=t[Number(a%BigInt(p))],B=t[Number(b%BigInt(p))],C=t[Number(c%BigInt(p))];
      const arr=new Int32Array(p);for(let w=0;w<p;w++)arr[w]=~(A[0][w]^B[0][w]^C[0][w])|A[1][w]|B[1][w]|C[1][w];
      return arr;
    });
    const found=[];for(let block=0;block<Math.ceil(cap/32);block++){
      let mask=-1;for(let i=0;mask&&i<pp.length;i++)mask&=masks[i][block%pp[i]];
      while(mask){const bit=mask&-mask;mask^=bit;const xnum=1+block*32+31-Math.clz32(bit);if(xnum>cap)continue;
        const x=BigInt(xnum);survivors++;
        if(square((1n+a*x)*(1n+b*x)*(1n+c*x)))found.push(String(x));
      }
    }
    for(const m of known)if(BigInt(m)<=BigInt(cap)&&!found.includes(m))throw Error("positive control missing");
    result.push({abc:row.abc,known:[...known],within:found,extra:found.filter(x=>!known.has(x))});
  }
  return {cap,curves:rows.length,positions:cap*rows.length,survivors,result};
}
const direct=sectors(12000,48,1).fields;
let directCount=0;
for(let q=1;q<=48;q++){
 const fast=markoffSectors(q,24000+q).seedLists,expected=direct.filter(v=>v.q===q);
 if(fast.size!==expected.length)throw Error("direct sector count");
 for(const row of expected)if((fast.get(2*row.h+q)||[]).join(",")!==row.seeds.join(","))throw Error("direct sector seeds");
 directCount+=expected.length;
}
const large=markoffSectors(1,1e15);
const single={N:large.N,roots:large.boundary,interior:large.interior,positiveSectors:large.seedLists.size,multiple:[...large.seedLists].filter(x=>x[1].length>1)};
const census=[],samples=[];
for(let q=1;q<=64;q++){
 const t=markoffSectors(q,1e10),r=markedRegular(q,t.seedLists,2);
 census.push({q,interior:t.interior,terminal:t.terminal,boundary:t.boundary,eligible:t.eligible,distinct:t.seedLists.size,multiple:[...t.seedLists].filter(x=>x[1].length>1),triples:r.triples,regular:r.regular});
 samples.push(...r.rows);
}
const directInterval=periodic(2**24,samples),overlap=overlapMarkoff(1e10,64);
console.log(JSON.stringify({directCount,single,census,samples,directInterval,overlap},null,2));
