// Exact finite audit of the new triple-gcd label moment. Run with node.
function audit() {
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a}, lcm=(a,b)=>a/gcd(a,b)*b;
 const bg=(a,b)=>{while(b)[a,b]=[b,a%b];return a}, bl=(a,b)=>a/bg(a,b)*b;
 const B=BigInt, mod=(x,m)=>((x%m)+m)%m;
 const ds=n=>{const a=[];for(let j=1;j*j<=n;j++)if(n%j===0){a.push(j);if(j*j!==n)a.push(n/j)}return a.sort((a,b)=>a-b)};
 const ph=n=>{let r=n;for(let p=2;p*p<=n;p++)if(n%p===0){r-=r/p;while(n%p===0)n/=p}if(n>1)r-=r/n;return r};
 let seed=0x7118d3;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
 const c={seed:"0x7118d3",families:0,consecutiveFamilies:0,overlappingFamilies:0,tripleTerms:0,divisorMomentChecks:0,shortIntervalChecks:0,overlapPairs:0,expandedSquareChecks:0,cancellationChecks:0,noncoprimeCancellationChecks:0,quotientWeightChecks:0,exactKernelChecks:0,diagonalChecks:0,phaseHitChecks:0,arithmeticFamilies:0,arithmeticRows:0,endpointSlopeChecks:0,fullGcdEndpointChecks:0,diagonalIncidenceChecks:0,offdiagFibreChecks:0,markedPathChecks:0,fullGcdMarkedPaths:0,negativeControls:0,failures:0};
 const ok=(v,msg)=>{if(!v){c.failures++;throw new Error(msg)}};
 const fam=[];
 for(let i=0;i<90;i++){const P=5+rand(90),R=1+rand(Math.min(12,P));fam.push({Q:Array.from({length:R},(_,j)=>P+j),width:R,consecutive:true})}
 for(let i=0;i<130;i++){const P=6+rand(100),R=2+rand(Math.min(10,P-1));const q=new Set();while(q.size<R)q.add(P+rand(P+1));fam.push({Q:[...q].sort((a,b)=>a-b)})}
 for(let i=0;i<80;i++){const f=2+rand(7),P=3+rand(22),R=2+rand(Math.min(10,P-1));fam.push({Q:Array.from({length:R},(_,j)=>f*(P+j)),width:f*(R-1)+1})}
 fam.push({Q:[6,9,10,12]},{Q:[30,42,45,50,54,60]});
 for(const {Q,width,consecutive} of fam){
  c.families++;if(consecutive)c.consecutiveFamilies++;
  let direct=0n,moment=0n,overlap=false;
  for(const q of Q)for(const r of Q)if(r!==q){if(gcd(q,r)>1){overlap=true;c.overlapPairs++}for(const s of Q)if(s!==q){direct+=B(gcd(gcd(q,r),s));c.tripleTerms++}}
  if(overlap)c.overlappingFamilies++;
  const div=new Map();for(const q of Q)for(const g of ds(q))div.set(g,(div.get(g)||0)+1);
  for(const [g,N] of div)moment+=B(ph(g))*B(N)*B(N-1)**2n;
  ok(moment===direct,"triple moment identity");c.divisorMomentChecks++;
  if(width!==undefined){ok(moment<=16n*B(width)**3n,"short interval moment");c.shortIntervalChecks++}
  const common=Q.reduce((a,b)=>bl(a,B(b)),1n);
  for(let j=0;j<3;j++){
   const q=Q[rand(Q.length)],t=1+rand(12),l=ds(t*q)[rand(ds(t*q).length)],other=Q.filter(r=>r!==q);
   const sum=other.reduce((a,r)=>a+B(gcd(r,l))*(common/B(r)),0n);
   let expanded=0n;
   for(const r of other)for(const s of other)for(const g of ds(r))for(const h of ds(s))if(l%lcm(g,h)===0)expanded+=B(ph(g))*B(ph(h))*(common/B(r))*(common/B(s));
   ok(sum*sum===expanded,"expanded square");c.expandedSquareChecks++;
   if(!other.length)continue;
   const r=other[rand(other.length)],s=other[rand(other.length)],L=2+rand(10);
   for(const g of ds(r))for(const h of ds(s)){
    const v=lcm(g,h),z=gcd(v,q),b=v/z,bound=gcd(gcd(g,h),q);
    ok(B(g)*B(h)*B(z)<=B(bound)*B(v)**2n,"valuation cancellation");
    ok(B(ph(g))*B(ph(h))*B(z)<=B(bound)*B(v)**2n,"phi cancellation");
    c.cancellationChecks++;if(z>1)c.noncoprimeCancellationChecks++;
    let wt=0n;
    for(let i=1;i<=2*L;i++){ok(((i*q)%v===0)===(i%b===0),"quotient divisibility");if(i%b===0)wt+=B(L+i)}
    ok(wt*B(b)<=6n*B(L)**2n,"quotient weight");c.quotientWeightChecks++;
   }
   const g=ds(r)[rand(ds(r).length)],h=ds(s)[rand(ds(s).length)],v=lcm(g,h);
   let D=1n;for(let i=1;i<=2*L;i++)D=bl(D,B(i));D*=B(q);
   let total=0n,maxTau=0;
   for(let i=1;i<=2*L;i++){const divs=ds(i*q);maxTau=Math.max(maxTau,divs.length);for(const d of divs)if(d%v===0)total+=B(L+i)*B(ph(d))*(D/B(d))**2n}
   ok(total*B(v)**2n<=6n*B(L)**2n*B(maxTau)*B(gcd(v,q))*D**2n,"exact quotient kernel");c.exactKernelChecks++;
   const X=2*Math.max(...Q)+rand(300),J=Math.floor(X/r);
   let directG=0n,divG=0n;for(let i=1;i<=J;i++)directG+=B(gcd(r*i,q));
   for(const f of ds(q))divG+=B(ph(f))*B(Math.floor(J/(f/gcd(f,r))));
   ok(directG===divG,"diagonal gcd formula");
   ok(directG<=B(J)*B(ds(q).length)*B(gcd(q,r)),"diagonal gcd upper");c.diagonalChecks++;
   const e=r*(1+rand(J)),L2=1+rand(20),a=rand(2*q)-q,phase=rand(q);
   let hits=0;for(let i=0;i<L2;i++)if(mod(a+i*e,q)===phase)hits++;
   ok(hits*q<=q+L2*gcd(e,q),"phase hit bound");c.phaseHitChecks++;
  }
 }
 const checkRows=(Q,rows,X,L)=>{
  c.arithmeticFamilies++;c.arithmeticRows+=rows.length;
  const site=new Map();
  for(const row of rows){ok(row.d>X/2&&row.d<=X&&row.d%row.q===0&&Q.includes(row.q),"valid row");row.sites=Array.from({length:L},(_,i)=>row.a+B(i)*B(row.d));for(const z of row.sites){if(!site.has(z))site.set(z,[]);site.get(z).push(row)}}
  ok(new Set(rows.map(r=>r.d)).size===rows.length,"distinct slopes");
  for(const q of Q){
   const V=[...site.keys()].filter(z=>site.get(z).some(r=>r.q!==q)),W=new Set(V);
   for(const z of V)for(const r of site.get(z))if(r.q!==q){ok(r.d%r.q===0,"endpoint marked envelope");c.endpointSlopeChecks++;if(r.d%q===0)c.fullGcdEndpointChecks++}
   for(const d of rows.filter(r=>r.q===q)){
    const phase=mod(d.a,B(q)),good=V.filter(z=>mod(z,B(q))===phase);
    let diag=0,upper=0;for(const z of good)diag+=site.get(z).filter(r=>r.q!==q).length;
    for(const r of rows)if(r.q!==q)upper+=r.sites.filter(z=>mod(z,B(q))===phase).length;
    ok(diag===upper&&good.length<=diag,"actual diagonal averaging");c.diagonalIncidenceChecks++;
    for(let i=0;i<good.length;i++)for(let j=i+1;j<good.length;j++){
     let delta=good[j]-good[i];if(delta<0n)delta=-delta;if(delta%B(d.d)!==0n)continue;
     const t=delta/B(d.d);ok(t>=1n&&t<=B(2*L)&&delta/t===B(d.d)&&delta%(t*B(q))===0n,"actual offdiag quotient");c.offdiagFibreChecks++;
    }
    for(const e of rows.filter(r=>r.q===q&&r!==d))for(let i=0;i<L;i++)for(let j=0;j<L;j++){
     if(i===j||(i+j)%2)continue;
     const u=e.sites[i],w=e.sites[j],x=e.sites[(i+j)/2];
     if(!d.sites.includes(u)||!W.has(x)||!W.has(w))continue;
     ok(2n*x-w===u&&mod(x,B(q))===phase&&mod(w,B(q))===phase&&mod(w-2n*x+d.a,B(d.d))===0n,"actual marked fibre");
     c.markedPathChecks++;
     if(site.get(x).some(r=>r.q!==q&&r.d%q===0)&&site.get(w).some(r=>r.q!==q&&r.d%q===0))c.fullGcdMarkedPaths++;
    }
   }
  }
 };
 checkRows([6,9],[{d:48,q:6,a:-48n},{d:42,q:6,a:0n},{d:36,q:9,a:42n},{d:54,q:9,a:84n}],60,5);
 for(let i=0;i<100;i++){
  const P=4+rand(12),X=5*P+rand(5*P),L=3+rand(6),Q=Array.from({length:Math.min(P,2+rand(5))},(_,j)=>P+j),rows=[];
  const shift=i%4===0?-(10n**24n):0n;
  for(let d=Math.floor(X/2)+1;d<=X;d++){const labels=Q.filter(q=>d%q===0);if(labels.length&&rand(3)!==0)rows.push({d,q:labels[rand(labels.length)],a:shift+B(rand(X))})}
  checkRows(Q,rows,X,L);
 }
 ok(c.fullGcdEndpointChecks>0&&c.fullGcdMarkedPaths>0&&c.noncoprimeCancellationChecks>0,"positive controls");
 ok((2*6)%4===0&&2%4!==0,"negative control quotient without gcd");c.negativeControls++;
 ok(gcd(6,36)===6&&36%9===0,"negative control distinct designation can share full gcd");c.negativeControls++;
 return c;
}
if (typeof module !== "undefined" && require.main === module) console.log(JSON.stringify(audit(),null,2));
