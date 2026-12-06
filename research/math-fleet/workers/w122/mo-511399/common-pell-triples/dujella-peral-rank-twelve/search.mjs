import {makeCurve} from '../eleven-five-mark-classes/group.mjs';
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
function coordinateTests(roots,base,gcd){
 const [,p,q]=roots,p0=p/base,q0=q/base,hits=Object.create(null),stats={finite:0,pass:[0,0,0,0],roots:[String(p0),String(q0)],eligible:[]};
 function test(nd,t,code){
  if(!nd)return;stats.finite++;let[N,D]=nd;if(D<0n){N=-N;D=-D;}if(N<=2n*q*D)return;stats.pass[t+1]++;
  D*=base;const g=gcd(N,D);N/=g;D/=g;if(q0*(q0-p0)*D*D>=p0*N)return;
  const k=String(N)+'/'+String(D);if(hits[k])throw Error('duplicate');hits[k]=true;
  stats.eligible.push([code,t,String(N),String(D)]);
 }

 return {test,stats};
}
function scanBalancedBox(cfg,lo,hi,sideSize=6){
 const {gs,roots,add,gcd}=makeCurve(cfg),[,p,q]=roots,base=gcd(p,q),op=jacobian(roots);
 if(gs.length!==2*sideSize)throw Error('half width');const H=3**sideSize;
 function halves(gens){
  let a=[{w:[],P:null}];for(const point of gens){const neg=[point[0],-point[1],point[2]],b=[];
   for(const r of a)for(const [t,T] of [[-1,neg],[0,null],[1,point]])b.push({w:[...r.w,t],P:add(r.P,T)});
   a=b;
  }return a;
 }
 const a=halves(gs.slice(0,sideSize)),b=halves(gs.slice(sideSize)),{test,stats}=coordinateTests(roots,base,gcd);let words=0;

 for(let i=lo;i<hi;i++)for(let j=0;j<H;j++){
  const code=i*H+j;if(code<=(H*H-1)/2)continue; // retain lexicographically positive words, one per opposite pair
  const P=op.add(a[i].P,b[j].P,true);if(!P)throw Error('dependence');words++;
  test(P,-1,code);for(let t=0;t<3;t++)test(op.shift(P,t),t,code);
 }
 return {lo,hi,words,...stats};
}function scanDiamond(cfg,part,stride,R=7){
 const {gs,roots,add,gcd}=makeCurve(cfg),[,p,q]=roots,base=gcd(p,q),op=jacobian(roots),sideSize=6;
 const width=2*R+1,H=width**sideSize;
 function halves(gens){
  const mul=gens.map(G=>{const t=[null,G];for(let k=2;k<=R;k++)t.push(add(t.at(-1),G));return t;});
  const byCost=Array.from({length:R+1},()=>[]);
  function walk(i,left,code,P,large){if(i===sideSize){byCost[R-left].push({code,P,large});return;}
   for(let j=-left;j<=left;j++){const T=mul[i][Math.abs(j)],V=j<0?[T[0],-T[1],T[2]]:T;walk(i+1,left-Math.abs(j),code*width+j+R,add(P,V),large||Math.abs(j)>1);}
  }walk(0,R,0,null,false);return byCost;
 }
 const A=halves(gs.slice(0,sideSize)),B=halves(gs.slice(sideSize)),{test,stats}=coordinateTests(roots,base,gcd);let words=0,leftIndex=0;

 for(let u=0;u<=R;u++)for(const a of A[u]){if(a.code<(H-1)/2)continue;
  if(leftIndex++%stride!==part)continue;
  for(let v=0;u+v<=R;v++)for(const b of B[v]){
   if(!(a.large||b.large))continue;const code=a.code*H+b.code;
   if(code<=(H*H-1)/2)continue;
   const P=op.add(a.P,b.P,true);if(!P)throw Error('dependent generators');words++;
   test(P,-1,code);for(let j=0;j<3;j++)test(op.shift(P,j),j,code);
  }
 }
 return {part,stride,R,words,...stats};
}function checkOrigins(row){
 const [p,q]=row.roots.map(BigInt),{gcd,sqrt}=makeCurve({p:String(p),q:String(q),gens:[]}),models=new Map;
 let inspected=0,secondRatio=0,thirdRatio=0;
 for(const [code,t,N,D] of row.eligible){const n=BigInt(N),d=BigInt(D),limit=(n-1n)/(q*d);
  for(let k=2n;k<=limit;k++){inspected++;const v=n-p*d*k,den=n-q*d*k;
   if(k*(n-p*d)%v)continue;secondRatio++;if(k*(n-q*d)%den)continue;thirdRatio++;
   const j=k*(n-p*d)/v,l=k*(n-q*d)/den,y=sqrt(k*j*l);if(y*y!==k*j*l)continue;
   const x=gcd(gcd(k-1n,j-1n),l-1n),abc=[k-1n,j-1n,l-1n].map(z=>z/x);if(abc.reduce((f,a)=>f*(1n+a*x),1n)!==y*y)throw Error('square');
   const key=String(abc);if(!models.has(key))models.set(key,{abc:abc.map(String),marks:[]});models.get(key).marks.push([String(x),String(y),code,t]);
  }
 }
 return {inspected,secondRatio,thirdRatio,models:[...models.values()]};
}
function verifyRankTwelve(r,assert){
 const cfg=r.curve,{gs,roots,gcd}=makeCurve(cfg),C=5448727291190824028230629n;
 assert.equal(roots[1],C+4n*451227432876860171037309n);
 assert.equal(roots[2],C+4n*910954389920845836020349n);
 assert.equal(gcd(roots[1],roots[2]),15n);assert.equal(gs.length,12);
 for(const [i,point] of r.points.entries()){
  const [j,X,Y]=point;assert.equal(Number(j),i+1);const d=i===11?9n:1n;
  const[x,dx='1']=X.split('/'),[y,dy='1']=Y.split('/');assert.equal(BigInt(dx),d*d);assert.equal(BigInt(dy),d**3n);
  assert.deepEqual(gs[i],[4n*BigInt(x)+C*d*d,8n*BigInt(y)+4n*BigInt(x)*d+4n*d**3n,d]);
  const[n,t,z]=gs[i];assert.equal(t*t,roots.reduce((p,u)=>p*(n-u*z*z),1n));
 }
 const cut=[364,456,547,638,729];let tests=0,words=0,eligible=0,ratios=0;
 for(const [mode,expected,expectedOrigins] of [['box',r.box,r.boxOrigins],['diamond',r.diamond,r.diamondOrigins]]){
  const rows=[];for(let i=0;i<4;i++){const row=mode==='box'?scanBalancedBox(cfg,cut[i],cut[i+1]):scanDiamond(cfg,i,4);
   assert.deepEqual(row,expected[i]);tests+=row.finite;words+=row.words;rows.push(row);
  }
  const e=rows.flatMap(r=>r.eligible),sum=checkOrigins({roots:rows[0].roots,eligible:e});
  assert.deepEqual(sum,expectedOrigins);eligible+=e.length;ratios+=sum.inspected;assert.equal(sum.secondRatio,0);
 }
 assert.equal(words,863840);assert.equal(tests,3455360);assert.equal(eligible,42);assert.equal(ratios,1516565);
 return {words,coordinates:tests,eligible,firstRatios:ratios,markedModels:0};
}
export {verifyRankTwelve};
