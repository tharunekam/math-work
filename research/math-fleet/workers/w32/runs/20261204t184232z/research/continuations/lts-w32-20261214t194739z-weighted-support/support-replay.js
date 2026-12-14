function replay(data,hall){
 const abs=a=>a<0n?-a:a,gcd=(a,b)=>b?gcd(b,a%b):abs(a),mod=(a,b)=>(a%b+b)%b,pop=n=>n.toString(2).replace(/0/g,"").length,cmp=(a,b)=>a<b?-1:a>b?1:0;
 const norm=(x,y)=>{let z=(2n*x-y)**2n+3n*y*y;if(z%4n)throw "norm";return z/4n};
 const d=(a,b)=>norm(a[1]-b[1],a[2]-b[2]),decode=L=>L.map(a=>[a[0],BigInt(a[1]),BigInt(a[2])]);
 function representations(n){if(n<1)return 0;let v=6;for(let p=2;p*p<=n;p++){if(n%p)continue;let e=0;while(n%p===0){n/=p;e++}if(p%3===1)v*=e+1;else if(p%3===2&&e%2)return 0}if(n>1){if(n%3===2)return 0;if(n%3===1)v*=2}return v}
 const repMemo=new Map(),rep=n=>{if(!repMemo.has(n))repMemo.set(n,representations(n));return repMemo.get(n)};
 let all=[],triangles=0,strictTriangles=0,capChecks=0,strictCap=0,edges=0;
 function check(ps,roots,offset,stats,kind,h,previousHall){
  const P=ps.map(BigInt),prod=t=>P.reduce((a,p,i)=>t>>i&1?a*p:a,1n),tag=a=>P.reduce((s,p,i)=>mod(a[1]+roots[i]*a[2],p)===offset[i]?s|1<<i:s,0);
  let A=decode(stats.A),B=decode(stats.B),Z=new Map(),R=0n,X=0n,g=0n,act=0,covered=0,min=Infinity,max=0;
  if(new Set([...A,...B].map(a=>a.slice(1).join(","))).size!==A.length+B.length)throw "duplicates";
  for(let a of [...A,...B]){if(tag(a)!==a[0]||pop(a[0])!==h)throw "wrong tag";let n=norm(a[1],a[2]);if(n>R)R=n}
  let ca=new Map(),cb=new Map();
  for(let [L,C] of [[A,ca],[B,cb]])for(let a of L){if(!C.has(a[0]))C.set(a[0],[]);C.get(a[0]).push(a)}
  for(let a of A)for(let b of B){let l=d(a,b);if(l<=0n||l%prod(a[0]&b[0]))throw "distance";Z.set(l,(Z.get(l)||0)+1);if(l>X)X=l;g=gcd(g,l);let mask=0;P.forEach((p,i)=>{if(l%p===0n)mask|=1<<i});act|=mask;if(mask)covered++;min=Math.min(min,pop(mask));max=Math.max(max,pop(mask));edges++}
  if(Z.size!==stats.K||X!==BigInt(stats.X)||g!==BigInt(stats.gcd)||R!==BigInt(stats.R2))throw "stats mismatch";
  if(kind!=="hall"&&(covered!==stats.covered||pop(act)!==stats.active||min!==stats.minDiv||max!==stats.maxDiv||[...ca.keys()].filter(t=>cb.has(t)).length!==stats.commonCells))throw "activity mismatch";
  let diaBounds=[],short= X < P.slice().sort(cmp).slice(0,h+1).reduce((a,b)=>a*b,1n);
  for(let [C,O,targets,pins] of [[ca,cb,A,B],[cb,ca,B,A]]){
   let eligible=[...C].filter(([t])=>O.has(t));let M=eligible.reduce((s,[t,L])=>s+L.length,0),cap=new Map(),totalQuotients=eligible.reduce((s,[t])=>s+X/prod(t),0n),pinned=new Map(),diagonalActual=0;
   for(let [t,L] of eligible){let pin=O.get(t)[0];for(let a of L){let l=d(pin,a);if(l%prod(t))throw "diag";pinned.set(l,(pinned.get(l)||0)+1)}}
   if(totalQuotients<=2000000n){
    for(let [t,L] of eligible){let p=prod(t);for(let k=1;k<=Number(X/p);k++){let q=Math.min(L.length,rep(k));if(q){let l=p*BigInt(k);cap.set(l,(cap.get(l)||0)+q)}}}
    for(let [l,v] of pinned)if(v>(cap.get(l)||0))throw "diag capacity";
    let maxCap=0;for(let v of cap.values())maxCap=Math.max(maxCap,v);
    let lower=maxCap?Math.ceil(M/maxCap):0,hist=new Map();for(let v of cap.values())hist.set(v,(hist.get(v)||0)+1);
    let rem=M,top=0;for(let [v,c] of [...hist].sort((a,b)=>b[0]-a[0])){if(rem<=0)break;let k=Math.min(c,Math.ceil(rem/v));top+=k;rem-=v*k}if(rem>0||top>Z.size)throw "top bound";
    let separate=0;if(short)for(let [t,L] of eligible){let p=prod(t),maxRep=0;for(let k=1;k<=Number(X/p);k++)maxRep=Math.max(maxRep,rep(k));if(!maxRep)throw "zero";separate+=Math.ceil(L.length/maxRep)}
    if(separate>pinned.size)throw "short diag";
    diaBounds.push({eligible:eligible.length,mass:M,quotientCount:String(totalQuotients),envelopeLabelCount:cap.size,maxCapacity:maxCap,lower,top,shortSeparate:separate,actualPinned:pinned.size,hall:previousHall??null});
   }else diaBounds.push({eligible:eligible.length,mass:M,quotientCount:String(totalQuotients),skipped:"quotient enumeration ceiling",actualPinned:pinned.size});
   for(let a of pins){let fibers=new Map();for(let b of targets){let l=d(a,b),k=b[0]+":"+l;if(!fibers.has(k))fibers.set(k,{t:b[0],l,bs:[]});fibers.get(k).bs.push(b)}
    for(let {t,l,bs} of fibers.values())if(bs.length>=2){
     let Q=t&~a[0],D0=prod(t)*prod(Q)**2n,D=D0;
     P.forEach((p,i)=>{if(Q>>i&1){let z=l;while(z%p===0n){D*=p;z/=p}}});
     let capAt=dv=>{if(dv>3n*l)return 2;let k=2;while(k<bs.length+100&&BigInt(k+1)**3n*dv<=287n*l)k++;return k};
     let old=capAt(D0),now=capAt(D);capChecks++;if(now<old)strictCap++;if(bs.length>now)throw "angular cap";
     for(let i=0;i<bs.length;i++)for(let j=i+1;j<bs.length;j++)for(let k=j+1;k<bs.length;k++){let b=bs[i],c=bs[j],d=bs[k],det=(c[1]-b[1])*(d[2]-b[2])-(c[2]-b[2])*(d[1]-b[1]);if(det===0n||det%D)throw "det";triangles++;if(D>D0)strictTriangles++}
    }
   }
  }
  all.push({ps,h,kind,n:A.length,K:Z.size,gcd:String(g),short,common:diaBounds[0].eligible,diag:diaBounds,completeEdges:A.length*B.length});
 }
 for(let x of data)for(let kind of ["initial","final","control"])check(x.ps,x.roots.map(BigInt),x.offset.map(BigInt),x[kind],kind,x.h,null);
 for(let x of hall){
  let roots=x.ps.map((p,i)=>{for(let v=0;v<p;v++)if((v*v+v+1)%p===0&&[...x.pointsA,...x.pointsB].every(a=>((BigInt(a[1])+BigInt(v)*BigInt(a[2]))%BigInt(p)===0n)===Boolean(a[0]>>i&1)))return BigInt(v);throw "root"});
  check(x.ps,roots,x.ps.map(()=>0n),{A:x.pointsA,B:x.pointsB,K:x.K,gcd:x.gcd,R2:x.radius2,X:x.X},"hall",x.h,Math.max(...x.side.map(s=>s.lower)));
 }
 return {edges,configurations:all.length,triangles,strictTriangles,capChecks,strictCap,repInputs:repMemo.size,all};
}
const fs=require('fs');
console.log(JSON.stringify(replay(JSON.parse(fs.readFileSync(process.argv[2])),JSON.parse(fs.readFileSync(process.argv[3]))),null,2));
