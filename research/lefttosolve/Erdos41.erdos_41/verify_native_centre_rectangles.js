function verifyNativeRectangles(){
 const S={averagingSystems:0,shiftVectors:0,fallingFactorial:0,nonvacuous:0,abstractRectangles:0,plantedRows:0,tripleSums:0,cells:0,wordPairs:0,reuse:0,conflictGraphs:0};
 const A=(x,m)=>{if(!x)throw Error(m)},rg=n=>Array.from({length:n},(_,i)=>i);
 let seed=4107;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
 const fall=(x,t)=>{let a=1n;for(let j=0;j<t;j++){if(x<=j)return 0n;a*=BigInt(x-j)}return a};
 for(let z=0;z<30;z++){
  const P=rg(4+rnd(4)),Q=rg(3+rnd(4)),k=1+rnd(2),T=rg(k).map(()=>rg(5+rnd(5)).filter((_,i)=>i===0||rnd(3)!==0));
  const lo=1-Q.length,W=T.map(x=>P.length-1+x[x.length-1]-lo+1);
  const L=T.reduce((a,x)=>a*BigInt(x.length),1n),V=W.reduce((a,x)=>a*BigInt(x),1n);
  let total=0n,best=0;
  function visit(z){if(z.length<k){for(let i=0;i<W[z.length];i++)visit(z.concat(lo+i));return;}let e=0;for(const p of P)for(const q of Q)if(T.every((x,j)=>x.includes(z[j]+q-p)))e++;total+=BigInt(e);best=Math.max(best,e);S.shiftVectors++;}
  visit([]);A(total===BigInt(P.length*Q.length)*L,"average");A(BigInt(best)*V>=total,"max");S.averagingSystems++;
 }
 for(let z=0;z<500;z++){
  const r=40+rnd(100),v=4+rnd(12),t=2+rnd(4),d=rg(v).map(()=>rnd(r+1)),E=d.reduce((a,b)=>a+b,0),F=d.reduce((a,b)=>a+fall(b,t),0n);
  A(F*BigInt(v)**BigInt(t-1)>=BigInt(Math.max(0,E-v*(t-1)))**BigInt(t),"Jensen");S.fallingFactorial++;
  if(E>=2*t*t*v){A(2n*F*BigInt(v)**BigInt(t-1)>=BigInt(E)**BigInt(t),"half bound");S.nonvacuous++;}
 }
 for(let z=0;z<20;z++){
  const r=40+rnd(10),v=9+rnd(6),rows=rg(r).map(()=>rg(v).filter(()=>rnd(5)!==0)),E=rows.reduce((a,b)=>a+b.length,0);
  if(E<8*v)continue;
  let best=0;for(let i=0;i<r;i++)for(let j=i+1;j<r;j++)best=Math.max(best,rows[i].filter(x=>rows[j].includes(x)).length);
  A(2n*BigInt(best)*BigInt(r*v)**2n>=BigInt(v)*BigInt(E)**2n,"rectangle");S.abstractRectangles++;
 }
 for(const [t,r,k] of [[2,2,1],[2,3,2],[3,3,1],[3,4,2],[2,5,3]])for(const reuse of [false,true]){
  let pow=1n;const basis=()=>{const x=pow;pow*=16n;return x};
  const P=rg(t).map(basis),Q=rg(r).map(basis),Z=rg(k).map(basis),sites=[...P,...Q],cohorts=[];
  for(let j=0;j<k;j++){
   const u=rg(reuse?Math.max(t,r):t*r).map(basis);sites.push(...u);const C=[];
   for(let i=0;i<t;i++)for(let l=0;l<r;l++){const a=u[reuse?(i+l)%u.length:i*r+l],b=basis(),c=Z[j]+Q[l]-P[i]-a-b;sites.push(b,c);C.push({i,l,w:[a,b,c]});A(P[i]+a+b+c===Q[l]+Z[j],"cell");S.cells++;}
   cohorts.push(C);
  }
  A(new Set(sites).size===sites.length,"sites");const min=sites.reduce((a,b)=>a<b?a:b),row=sites.map(x=>x-min+1n),sums=new Set();
  for(let i=0;i<row.length;i++)for(let j=i;j<row.length;j++)for(let l=j;l<row.length;l++){const x=row[i]+row[j]+row[l];A(!sums.has(x),"B3");sums.add(x);S.tripleSums++;}
  S.plantedRows++;const G=rg(r).map(()=>new Set());
  for(const C of cohorts)for(let a=0;a<C.length;a++)for(let b=a+1;b<C.length;b++){
   const x=C[a],y=C[b],n=x.w.filter(q=>y.w.includes(q)).length;A(n<=1,"linear");if(x.i===y.i||x.l===y.l)A(!n,"row/column");
   if(n){G[x.l].add(y.l);G[y.l].add(x.l);S.reuse++;}S.wordPairs++;
  }
  A(G.every(x=>x.size<=3*k*t*(t-1)),"degree");const I=[];for(let l=0;l<r;l++)if(I.every(q=>!G[l].has(q)))I.push(l);
  A(I.length*(1+3*k*t*(t-1))>=r,"independent");
  for(const C of cohorts){const w=C.filter(x=>I.includes(x.l)).flatMap(x=>x.w);A(new Set(w).size===w.length,"disjoint");}S.conflictGraphs++;
 }
 return S;
}
console.log(JSON.stringify(verifyNativeRectangles(),null,2));
