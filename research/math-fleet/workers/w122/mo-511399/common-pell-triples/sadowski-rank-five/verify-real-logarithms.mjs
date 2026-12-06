import { readFileSync } from 'node:fs';

function check(b,msg){if(!b)throw Error(msg);}
function abs(n){return n<0n?-n:n;}
function ceil(n,d){return (n+d-1n)/d;}
function isqrt(n){if(n<2n)return n;let q=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const h=(q+n/q)/2n;if(h>=q)return q;q=h;}}
function dot(r,s){return r.reduce((v,n,i)=>v+n*s[i],0n);}
function logs(precision){
 const T=10n**BigInt(precision),one=[T,T];
 const plus=([a,b],[c,d])=>[a+c,b+d], mul=([a,b],[c,d])=>[a*c/T,ceil(b*d,T)];
 const div=([a,b],[c,d])=>[a*T/d,ceil(b*T,c)];
 const squareRoot=([lo,hi])=>[isqrt(lo*T),isqrt(hi*T)+1n];
 function rf(args){
  let v=args.map(([n,d])=>[n*T/d,ceil(n*T,d)]);
  for(let i=0;i<105;i++){
   const [a,b,c]=v.map(squareRoot),lam=plus(mul(a,b),plus(mul(a,c),mul(b,c)));
   v=v.map(u=>{const [l,h]=plus(u,lam);return[l/4n,ceil(h,4n)];});
  }
  const mx=v.map(r=>r[1]).reduce((a,b)=>a>b?a:b),center=[mx,mx];
  const q=v.map(([l,h])=>div([mx-h,mx-l],center));const delta=q.map(r=>r[1]).reduce((a,b)=>a>b?a:b);
  check(2n*delta<T,'Taylor contraction');
  const terms=Math.ceil(precision/53)+5;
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
 const p=466830n,q=480260n,roots=[0n,p,q],points=[[489060n,-9781200n],[487179n,-8282043n],[483210n,-4832100n],[480480n,-1201200n],[495144n,14445288n]];
 const period=rf([[q,1n],[0n,1n],[q-p,1n]]).map(x=>2n*x);
 const signs=[],theta=points.map(([x,y])=>{check(y*y===x*(x-p)*(x-q),'generator');const n=3n*x*x-2n*(p+q)*x+p*q,d=2n*y,z=n*n+(p+q-2n*x)*d*d,den=d*d;
  signs.push((n*(x*den-z)-y*d*den)*d>0n?1:-1);
  return div(rf(roots.map(e=>[z-e*den,den])),period);
 });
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
function splitPhase(data,cap){
 const q=10n**24n,scale=10n**BigInt(data.precision),w=data.absoluteDoubledAngles.map(([l,h],i)=>{const a=BigInt(l)*q/scale;check(a===BigInt(h)*q/scale,'angle quantization');return BigInt(data.signs[i])*a;});
 const mod=n=>(n%q+q)%q,sub=[],width=2*cap+1;
 for(let c=-cap;c<=cap;c++)for(let d=-cap;d<=cap;d++)for(let e=-cap;e<=cap;e++)sub.push([mod(-BigInt(c)*w[2]-BigInt(d)*w[3]-BigInt(e)*w[4]),((c+cap)*width+d+cap)*width+e+cap]);
 sub.sort((a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:0);let best=q,found=null;
 for(let a=-cap;a<=cap;a++)for(let b=-cap;b<=cap;b++){
 const v=mod(BigInt(a)*w[0]+BigInt(b)*w[1]);let l=0,r=sub.length;
 while(l<r){const k=(l+r)>>>1;if(sub[k][0]<v)l=k+1;else r=k;}
 for(let offset=-2;offset<=1;offset++){const [n,i]=sub[(l+offset+sub.length)%sub.length];const e=i%width-cap,d=Math.floor(i/width)%width-cap,c=Math.floor(i/(width*width))-cap;
 if(!(a||b||c||d||e))continue;const diff=abs(n-v),dist=diff*2n<q?diff:q-diff;
 if(dist<best){best=dist;found=[a,b,c,d,e];}}
 }
 const lower=best-5n*BigInt(cap);check(lower>0n,'nonzero separation');
 const zBound=480260n+(218n*q)**2n/(lower*lower)+1n;
 const hUb=694n*BigInt(zBound.toString(2).length)+10000n;
 const next=Number(isqrt(1000n*hUb/91319n));
 return {cap,cubeNonzero:String(BigInt(width)**5n-1n),left:width**2,right:sub.length,signedFloors:w.map(String),minMod:String(best),minWithRounding:String(lower),witness:found,zBound:String(zBound),next};
}
function checkAll(expected) {
 const rf=logs(2260);
 check(rf.period[0]*109n>10n**2260n,'period lower bound');
 const data={precision:rf.precision,signs:rf.signs,period:rf.period.map(String),absoluteDoubledAngles:rf.theta.map(row=>row.map(String)),tiers:[[2125,350],[32,4],[19,2]].map(([c,h])=>lattice(rf,c,h))};
 check(JSON.stringify(data)===JSON.stringify(expected.logarithms),'logarithm and lattice reproduction');
 const phase=[33,27,25].map(n=>splitPhase(data,n));
 check(JSON.stringify(phase)===JSON.stringify(expected.finite),'final phase reduction');
 return {rank:5,coefficientBound:25,rawCoordinateCeiling:phase.at(-1).zBound};
}
const certificate=JSON.parse(readFileSync(new URL('./real-logarithms.json',import.meta.url),'utf8'));
console.log(JSON.stringify(checkAll(certificate)));
