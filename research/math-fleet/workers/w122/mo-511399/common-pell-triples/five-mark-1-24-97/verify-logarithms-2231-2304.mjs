import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {deepStrictEqual} from 'node:assert/strict';

// Directed Carlson intervals and unimodular reduction from W122 origin-catalog/origin-catalog.mjs.
// The proposed floating-point row operations are certified by exact integer Gram determinants.
function check(b,msg){if(!b)throw Error(msg);}
function abs(n){return n<0n?-n:n;}
function ceil(n,d){return (n+d-1n)/d;}
function isqrt(n){if(n<2n)return n;let q=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const h=(q+n/q)/2n;if(h>=q)return q;q=h;}}
function dot(r,s){return r.reduce((v,n,i)=>v+n*s[i],0n);}

function gcd(a,b){a=abs(a);b=abs(b);while(b){const v=a%b;a=b;b=v;}return a;}
function rat(n,d=1n){check(d!==0n,'zero denominator');if(d<0n){n=-n;d=-d;}const h=gcd(n,d);return[n/h,d/h];}
function jacobian(roots) {
 const A=-roots[1]-roots[2],B=roots[1]*roots[2];
 function normalize(x,y,z){if(z<0n){z=-z;y=-y;}const g=gcd(x,z*z),s=isqrt(g);check(s*s===g&&y%(s*g)===0n,'weighted cancellation');return[x/g,y/(s*g),z/s];}
 function add(P,Q,xOnly=false){if(!P||!Q){const v=P||Q;return v&&xOnly?[v[0],v[2]*v[2]]:v;}
  const [x,y,z]=P,[u,v,w]=Q,z2=z*z,w2=w*w,U=x*w2,V=u*z2,S=y*w2*w,R=v*z2*z;let h,n,X,Y,Z;
  if(U===V){if(S===-R)return null;n=3n*x*x+2n*A*x*z2+B*z2*z2;h=2n*y;Z=h*z;X=n*n-h*h*(2n*x+A*z2);if(xOnly)return[X,Z*Z];Y=n*(x*h*h-X)-y*h*h*h;}
  else{n=R-S;h=V-U;Z=h*z*w;X=n*n-h*h*(U+V+A*z2*w2);if(xOnly)return[X,Z*Z];Y=n*(U*h*h-X)-S*h*h*h;}
  return normalize(X,Y,Z);
 }
 function shift(x,t){const e=roots[t];if(!x)return[e,1n];const[n,d]=x,v=n-e*d;if(!v)return null;
  const u=e*v+d*(e-roots[(t+1)%3])*(e-roots[(t+2)%3]);return v>0n?[u,v]:[-u,-v];}
 return{add,shift};
}
function logs(M,precision){
 const T=10n**BigInt(precision),one=[T,T];
 const plus=([a,b],[c,d])=>[a+c,b+d], mul=([a,b],[c,d])=>[a*c/T,ceil(b*d,T)];
 const div=([a,b],[c,d])=>[a*T/d,ceil(b*T,c)];
 const squareRoot=([lo,hi])=>[isqrt(lo*T),isqrt(hi*T)+1n];
 function rf(args){
  let v=args.map(([n,d])=>[n*T/d,ceil(n*T,d)]);
  for(let i=0;i<45;i++){
   const [a,b,c]=v.map(squareRoot),lam=plus(mul(a,b),plus(mul(a,c),mul(b,c)));
   v=v.map(u=>{const [l,h]=plus(u,lam);return[l/4n,ceil(h,4n)];});
  }
  const mx=v.map(r=>r[1]).reduce((a,b)=>a>b?a:b),center=[mx,mx];
  const q=v.map(([l,h])=>div([mx-h,mx-l],center));const delta=q.map(r=>r[1]).reduce((a,b)=>a>b?a:b);
  check(2n*delta<T,'Taylor contraction');
  const terms=Math.ceil(precision/22)+5;
  let a=[one];
  for(const t of q){let power=one,beta=one;const h=[];
   for(let j=0;j<=terms;j++){h.push(mul(power,beta));power=mul(power,t);const n=BigInt(2*j+1),d=BigInt(2*j+2);beta=[beta[0]*n/d,ceil(beta[1]*n,d)];}
   const out=Array.from({length:terms+1},()=>[0n,0n]);
   for(let i=0;i<a.length;i++)for(let j=0;i+j<=terms;j++)out[i+j]=plus(out[i+j],mul(a[i],h[j]));a=out;
  }
  let total=[0n,0n];for(let j=0;j<=terms;j++){const d=BigInt(2*j+1);total=plus(total,[a[j][0]/d,ceil(a[j][1],d)]);}
  let tail=T;for(let j=0;j<=terms;j++)tail=ceil(tail*delta,T);total[1]+=8n*BigInt(terms+3)**2n*tail;
  return div(total,squareRoot(center));
 }

 const [zero,p,q]=M.roots,period=rf([[q,1n],[zero,1n],[q-p,1n]]).map(v=>2n*v);
 const signs=[],theta=M.gens.map(P=>{const [x,y,z]=M.op.add(P,P),d=z*z;signs.push(y>0n?1n:-1n);return div(rf(M.roots.map(e=>[x-e*d,d])),period);});
 return {precision,period,theta,signs};
}
function det(m){let r=m.map(row=>row.slice()),old=1n,sign=1n;
 for(let i=0;i<r.length-1;i++){let k=i;while(k<r.length&&!r[k][i])k++;if(k===r.length)return 0n;
  if(i!==k){[r[i],r[k]]=[r[k],r[i]];sign=-sign;}
  const p=r[i][i];for(let a=i+1;a<r.length;a++)for(let b=i+1;b<r.length;b++){const n=r[a][b]*p-r[a][i]*r[i][b];check(n%old===0n,'Bareiss');r[a][b]=n/old;}old=p;
 }return sign*r.at(-1).at(-1);
}
function gs(rows){
 const b=x=>abs(x).toString(2).length,top=Math.max(...rows.flat().map(b));const sf=x=>{if(x===0n)return 0;const sh=Math.max(0,b(x)-50);return(x<0n?-1:1)*Number(abs(x)>>BigInt(sh))*2**(sh-top);};
 const dp=(r,s)=>r.reduce((v,n,i)=>v+n*s[i],0);const v=[],mu=[],length=[];
 for(let i=0;i<rows.length;i++){const x=rows[i].map(sf),z=Array(rows.length).fill(0);
  for(let run=0;run<2;run++)for(let j=0;j<i;j++){const t=dp(x,v[j])/length[j];z[j]+=t;for(let k=0;k<x.length;k++)x[k]-=t*v[j][k];}
  const h=dp(x,x);check(h>0,'floating row rank');v.push(x);mu.push(z);length.push(h);
 }return {mu,length};
}
function lattice(angles,digits,heightDigits){const dim=angles.theta.length+1;
 const T=10n**BigInt(angles.precision),H=10n**BigInt(heightDigits);const u=Array.from({length:dim},(_,i)=>Array.from({length:dim},(_,j)=>i===j?1n:0n));
 let w,rows,rounds=0;
 for(let d=4;;d=Math.min(d+7,digits)){const C=10n**BigInt(d);w=angles.theta.map(([l,h])=>{const v=l*C/T;check(v===h*C/T,'rounding');return v;});
  rows=u.map(z=>[...z.slice(0,dim-1),dot(z.slice(0,dim-1),w)+z[dim-1]*C]);
  let k=1;while(k<dim){rounds++;let g=gs(rows);for(let j=k-1;j>=0;j--){const v=Math.round(g.mu[k][j]);if(!v)continue;check(Number.isSafeInteger(v),'integer proposal');for(const m of [rows,u])for(let s=0;s<dim;s++)m[k][s]-=BigInt(v)*m[j][s];g=gs(rows);}
   if(g.length[k]>=(.75-g.mu[k][k-1]**2)*g.length[k-1])k++;else{for(const m of [rows,u])[m[k],m[k-1]]=[m[k-1],m[k]];k=Math.max(k-1,1);}
  }if(d===digits)break;
 }
 check(abs(det(u))===1n,'unimodularity');
 const g=rows.map(r=>rows.map(s=>dot(r,s)));let prev=1n;
 for(let k=1;k<=dim;k++){const d=det(g.slice(0,k).map(r=>r.slice(0,k)));check(d>BigInt(dim*dim+dim-1)*H*H*prev,'Gram floor');prev=d;}
 return {scaleDigits:digits,heightDigits,weights:w.map(String),matrix:u.map(row=>row.map(String))};
}

function computeCertificate(config){
  const roots=config.roots.map(BigInt), qMax=roots[2];
  check(roots.length===3 && roots[0]===0n && 0n<roots[1]&&roots[1]<qMax,'three split roots');
  const gens=config.generators.map(P=>P.map(BigInt));
  const op=jacobian(roots), M={roots,gens,op};
  for(const [x,y,z] of gens) check(y*y===roots.reduce((v,r)=>v*(x-r*z*z),1n),'generator not on curve');
  const doubles=gens.map(P=>op.add(P,P));
  const angles=logs(M,config.precision),scale=10n**BigInt(angles.precision);
  const periodDen=BigInt(config.periodLowerDenominator), low=BigInt(config.lowerHeightThousandths), loss=1000n*BigInt(config.heightUpperLoss);
  check(periodDen*angles.period[0]>scale,'real period lower bound');
  const logarithms={precision:angles.precision,period:angles.period.map(String),absoluteDoubledAngles:angles.theta.map(t=>t.map(String)),signs:angles.signs.map(Number)};
  const capFromZ=z=>Number(isqrt((694n*BigInt(z.toString(2).length)+loss)/low));
  const tiers=[];
  for(const [digits,heightDigits] of config.stages){
    const C=10n**BigInt(digits),H=10n**BigInt(heightDigits);
    const cert=lattice(angles,digits,heightDigits);
    const weights=cert.weights.map(BigInt),U=cert.matrix.map(r=>r.map(BigInt));
    const basis=U.map(row=>[...row.slice(0,3),dot(row.slice(0,3),weights)+C*row[3]]);
    const gram=basis.map(r=>basis.map(s=>dot(r,s)));let previous=1n;
    const ratios=basis.map((_,i)=>{const v=det(gram.slice(0,i+1).map(r=>r.slice(0,i+1)));check(v>19n*H*H*previous,'Gram-Schmidt lower bound');const bits=v.toString(2).length;previous=v;return bits;});
    const z=qMax+(2n*periodDen*C/H)**2n,cap=capFromZ(z);
    tiers.push({...cert,leadingGramDeterminantBits:ratios,rawBoundBits:z.toString(2).length,cap});
  }
  const Q=10n**40n,ws=angles.theta.map(([lo,hi],i)=>{const w=lo*Q/scale;check(w===hi*Q/scale,'finite precision');return w*angles.signs[i];});
  const finite=[];let cap=tiers.at(-1).cap;
  for(;;){let best=Q,witness,zMax=0n,eligibleCap=0,eligibleWords=0,words=0;
    for(let i=0;i<=cap;i++)for(let j=i?-cap:0;j<=cap;j++)for(let k=(i||j)?-cap:1;k<=cap;k++){
      const n=[i,j,k].map(BigInt),a=abs(dot(n,ws))%Q;
      const lower=(2n*a<Q?a:Q-a)-n.reduce((s,v)=>s+abs(v),0n);
      check(lower>0n,'insufficient interval precision');
      const z=qMax+(2n*periodDen*Q)**2n/(lower*lower)+1n;
      if(lower<best){best=lower;witness=[i,j,k];}if(z>zMax)zMax=z;
      const norm=Math.max(i,Math.abs(j),Math.abs(k));
      if(norm<=capFromZ(z)){eligibleCap=Math.max(eligibleCap,norm);eligibleWords++;}words++;
    }
    finite.push({cap,globalCap:capFromZ(zMax),eligibleCap,eligibleWords,words,witness,minLower:String(best),zMax:String(zMax)});
    if(eligibleCap>=cap)break;cap=eligibleCap;
  }
  const reductions=[5,7].map(p=>{const b=BigInt(p);check(roots[1]*qMax*(qMax-roots[1])%b!==0n,'bad reduction');let n=1;for(let x=0;x<p;x++)for(let y=0;y<p;y++)if((x*(x-Number(roots[1]%BigInt(p)))*(x-Number(qMax%BigInt(p)))-y*y)%p===0)n++;return[p,n]});
  check(reductions[0][1]===8&&reductions[1][1]===12,'torsion audit');
  return {roots:roots.map(String),generators:gens.map(P=>P.map(String)),doubles:doubles.map(P=>P.map(String)),reductions,logarithms,tiers,finite,coefficientBound:cap};
}

export {computeCertificate};
const parameters = {
  "roots": [
    "0",
    "2231",
    "2304"
  ],
  "generators": [
    [
      "368",
      "36432",
      "1"
    ],
    [
      "552",
      "40296",
      "1"
    ],
    [
      "1104",
      "38640",
      "1"
    ]
  ],
  "precision": 1520,
  "periodLowerDenominator": 8,
  "lowerHeightThousandths": 226,
  "heightUpperLoss": 9,
  "stages": [
    [
      1425,
      350
    ],
    [
      18,
      3
    ]
  ]
};
if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href){
  const answer=computeCertificate(parameters);
  if(process.argv.includes('--emit')) console.log(JSON.stringify(answer,null,2));
  else {
    const expected=JSON.parse(readFileSync(new URL('./logarithms-2231-2304.json',import.meta.url),'utf8'));
    deepStrictEqual(answer,expected);
    console.log(JSON.stringify({bound:answer.coefficientBound,eligible:answer.finite.at(-1).eligibleWords}));
  }
}
