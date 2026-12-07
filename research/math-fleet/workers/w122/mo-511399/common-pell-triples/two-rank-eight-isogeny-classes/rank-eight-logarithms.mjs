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



function rankEightLattices(cfg,constants,Cplus,serial,lib,progress){
 const angles={precision:serial.precision,period:serial.period.map(BigInt),theta:serial.theta.map(pair=>pair.map(BigInt)),signs:serial.signs.map(BigInt)};
 const T=10n**BigInt(angles.precision),D=(T+angles.period[0]-1n)/angles.period[0],q=BigInt(cfg.q);
 let bound=null;const tiers=[];
 for(const [hd,trials] of [[350,[3195,3205,3220]],[4,[49,53,58]],[2,[23,26,29,33]]]){
  const H=10n**BigInt(hd);if(bound!==null&&BigInt(bound)>H)throw Error('lattice input');
  let accepted=null;
  for(const sd of trials){
   try{accepted=lib.lattice(angles,sd,hd);break;}
   catch(error){if(!String(error).includes('Gram floor'))throw error;if(progress)progress('retry',sd,hd);}
  }
  if(!accepted)throw Error('lattice scale trials failed '+hd);
  const C=10n**BigInt(accepted.scaleDigits),z=q+(2n*D*C/H)**2n;
  bound=Number(lib.isqrt((4164n*BigInt(z.toString(2).length)+1000n*Cplus)*BigInt(constants.scale)/(6000n*BigInt(constants.lambdaNum))));
  tiers.push({...accepted,zBound:String(z),coefficientBound:bound});
  if(progress)progress('passed',accepted.scaleDigits,bound);
 }
 return{rank:cfg.gens.length,precision:angles.precision,realPeriod:serial.period,inversePeriodCeiling:String(D),absoluteDoubledAngles:serial.theta,signs:angles.signs.map(Number),tiers,phases:[],coefficientBound:bound};
}
function finitePeriodBounds(cfg,gram,plus,stage) {
 const Q=1n<<62n, T=10n**BigInt(stage.precision), rank=cfg.gens.length;
 const roots=[0n,BigInt(cfg.p),BigInt(cfg.q)],q=roots[2],D=BigInt(stage.inversePeriodCeiling);
 function root(n){if(n<2n)return n;let a=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const b=(a+n/a)/2n;if(b>=a)return a;a=b;}}
 const mod=x=>(x%Q+Q)%Q,weights=stage.absoluteDoubledAngles.map(([lo,hi],i)=>{
   const l=BigInt(lo)*Q/T,h=BigInt(hi)*Q/T;
   if(l!==h)throw Error('uncertain angle floor');
   return BigInt(stage.signs[i])*l;
 });
 function cap(z){return Number(root((4164n*BigInt(z.toString(2).length)+1000n*plus)*BigInt(gram.scale)/(6000n*BigInt(gram.lambdaNum))));}
 function finite(m){
  const split=Math.floor(rank/2),width=2*m+1,size=width**(rank-split);
  if(!Number.isSafeInteger(size)||size>10000000)throw Error('period table memory ceiling '+size);
  const residues=new BigUint64Array(size);
  function tuples(start,end,sign,visit){
   function go(i,sum,code,active){
    if(i===end){visit(sum,code,active);return;}
    const weight=sign*weights[i];let current=mod(sum-BigInt(m)*weight);
    for(let k=-m;k<=m;k++){
     go(i+1,current,code*width+k+m,active||k!==0);
     current+=weight;if(current<0n)current+=Q;else if(current>=Q)current-=Q;
    }
   }
   go(start,0n,0,false);
  }
  let count=0;
  tuples(split,rank,-1n,x=>{residues[count++]=x;});
  if(count!==size)throw Error('period table count');
  residues.sort();
  let best=Q,bestLeft=0,matchingRight=0n;
  const zeroPrefix=residues.length>1&&residues[0]===0n&&residues[1]===0n;
  if(zeroPrefix)throw Error('right period zero collision');
  tuples(0,split,1n,(x,code,active)=>{
   let lo=0,hi=size;
   while(lo<hi){const i=Math.floor((lo+hi)/2);if(residues[i]<x)lo=i+1;else hi=i;}
   for(let offset=-2;offset<=1;offset++){
    const i=(lo+offset+size)%size,target=residues[i];
    if(!active&&target===0n)continue;
    const difference=x>target?x-target:target-x;
    const distance=difference<Q-difference?difference:Q-difference;
    if(distance<best){best=distance;bestLeft=code;matchingRight=target;}
   }
  });
  let rightCode=null;
  tuples(split,rank,-1n,(x,code)=>{if(x===matchingRight&&rightCode===null)rightCode=code;});
  if(rightCode===null)throw Error('period witness missing');
  function decode(code,n){const v=[];for(let i=0;i<n;i++){v.unshift(code%width-m);code=Math.floor(code/width);}return v;}
  const witness=[...decode(bestLeft,split),...decode(rightCode,rank-split)];
  if(!witness.some(Boolean))throw Error('zero witness');
  const lower=best-BigInt(rank*m);
  if(lower<=0n)throw Error('finite distance at 62 bits is insufficient '+best);
  const z=q+(2n*D*Q)**2n/(lower*lower)+1n;
  return{input:m,grid:String(Q),rightResidues:size,minDistance:String(best),lower:String(lower),witness,zBound:String(z),coefficientBound:cap(z)};
 }
 let bound=stage.coefficientBound;
 const phases=[];
 for(;;){const r=finite(bound);phases.push(r);if(r.coefficientBound>=bound)break;bound=r.coefficientBound;}
 return {...stage,phases,coefficientBound:bound};
}

function rankEightLogarithms(cfg,constants,Cplus) {
  const roots=[0n,BigInt(cfg.p),BigInt(cfg.q)],gens=cfg.gens.map(row=>row.map(BigInt));
  const directed=logs({roots,gens,op:jacobian(roots)},3330);
  const serial={precision:directed.precision,period:directed.period.map(String),
    theta:directed.theta.map(pair=>pair.map(String)),signs:directed.signs.map(String)};
  const stage=rankEightLattices(cfg,constants,Cplus,serial,{lattice,isqrt});
  return finitePeriodBounds(cfg,constants,Cplus,stage);
}
export {rankEightLogarithms};
