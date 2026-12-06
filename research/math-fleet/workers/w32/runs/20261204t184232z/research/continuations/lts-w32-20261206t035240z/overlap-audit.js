function overlapAudit(rows){
 const gcd=(a,b)=>b===0n?a:gcd(b,a%b),prod=a=>a.reduce((x,y)=>x*y,1n);
 const cases=[],allChecks={supportComparisons:0,localWedgeChecks:0};
 const N=(a,b)=>(a[0]-b[0])**2+(a[1]-b[1])**2;
 for(const row of rows){
  const {n,R}=row,blocks=row.blocks.map(ps=>ps.map(BigInt)),ps=blocks.flat(),P=prod(ps),den=P*P;
  for(const family of [[3,5,6],[7]]){
   const supports=Array.from({length:1<<ps.length},(_,m)=>prod(ps.filter((p,i)=>m>>i&1)));
   const L=[];
   for(const mask of family){
    let arr=[1n];for(let i=0;i<blocks.length;i++)if(mask>>i&1)arr=arr.flatMap(d=>blocks[i].map(p=>d*p));L.push(...arr);
   }
   if(new Set(L.map(String)).size!==L.length)throw Error("duplicate alphabet");
   const weight=(d,e)=>2n**BigInt(ps.filter(p=>d%p===0n||e%p===0n).length);
   const S0=L.reduce((a,d)=>a+L.reduce((b,e)=>b+weight(d,e),0n),0n);
   const direct=(h)=>L.reduce((a,d)=>a+L.reduce((b,e)=>b+weight(d,e)*gcd(gcd(d,e),h)*(den/(d*e)),0n),0n);
   const factor=(h)=>{
    let s0=0n,s1=0n;
    for(const j of family)for(const k of family){
     let v0=1n,v1=1n;
     for(let i=0;i<blocks.length;i++){
      const primes=blocks[i],m=BigInt(primes.length),q=prod(primes)**2n,r=Number((j>>i)&1)+Number((k>>i)&1);
      if(r===0){v1*=q;continue;}
      const a=primes.reduce((s,p)=>s+q/p,0n);
      if(r===1){v0*=2n*m;v1*=2n*a;continue;}
      const pprod=prod(primes),sum=primes.reduce((s,p)=>s+pprod/p,0n);
      const diag=primes.reduce((s,p)=>s+q/(p*p),0n),excess=primes.reduce((s,p)=>s+(h%p===0n?2n*(p-1n)*q/(p*p):0n),0n);
      v0*=4n*m*m-2n*m;v1*=4n*sum*sum-2n*diag+excess;
     }
     s0+=v0;s1+=v1;
    }return [s0,s1];
   };
   const table=supports.map(h=>{const [a,b]=factor(h),d=direct(h);if(a!==S0||b!==d)throw Error("factorization");allChecks.supportComparisons++;return {h,s:b};});
   const dmin=L.reduce((x,y)=>x<y?x:y),W=Math.max(...L.flatMap(d=>L.map(e=>ps.filter(p=>d%p===0n||e%p===0n).length)));
   const coarseS0=BigInt(L.length)**2n*2n**BigInt(W);
   const bound=(E)=>{
    if(E<16*n)return null; // eta*n >= 16
    // H = 128 R²/(eta*n) = 128 R²*n/E.
    const Hnum=128n*BigInt(R)**2n*BigInt(n),Hden=BigInt(E);
    let best=table.filter(x=>x.h*Hden<=Hnum).reduce((a,b)=>a.s>b.s?a:b);
    const upperNum=2n*S0*den+8n*BigInt(R)**2n*best.s; // divide by den
    // previous bound after applying the same square simplification, no rounding
    const coarseNum=2n*coarseS0*Hden*dmin*dmin+8n*BigInt(R)**2n*coarseS0*Hnum;
    const coarseDen=Hden*dmin*dmin;
    if(upperNum*coarseDen>coarseNum*den)throw Error("coarse domination");
    const wedgeLowerNum=BigInt(E)**2n,wedgeLowerDen=4n*BigInt(n)**3n;
    return {Hnum:String(Hnum),Hden:String(Hden),maxSupport:String(best.h),S1num:String(best.s),S1den:String(den),upperNum:String(upperNum),upperDen:String(den),coarseNum:String(coarseNum),coarseDen:String(coarseDen),oldOverNew:Number(coarseNum)/Number(coarseDen)/(Number(upperNum)/Number(den)),excluded:upperNum*wedgeLowerDen<wedgeLowerNum*den};
   };
   const checks=[];
   for(const tag of ["seed","constrained","compact"]){
    const {A,B,E,E3}=row[tag],covered=family.length===1?E3:E;
    if(covered<16*n)continue;
    const eta=covered/(n*n),k=Math.floor(Math.sqrt(eta*n/4)),M=Math.ceil(4/eta),cells=new Map();
    for(const a of A){let i=Math.min(k-1,Math.floor((a[0]+R)*k/(2*R))),j=Math.min(k-1,Math.floor((a[1]+R)*k/(2*R))),key=i+","+j;if(!cells.has(key))cells.set(key,[]);cells.get(key).push(a);}
    const groups=[];for(const g of cells.values())for(let i=0;i<g.length;i+=M)groups.push(g.slice(i,i+M));
    const isCovered=(a,b)=>L.some(d=>BigInt(N(a,b))%d===0n);
    let best=null,c=-1,total=0,ordered=0;
    for(const g of groups)for(let i=0;i<g.length;i++)for(let j=i+1;j<g.length;j++){
     const v=B.filter(b=>isCovered(g[i],b)&&isCovered(g[j],b)).length;total+=2*v;ordered+=2;
     if(v>c){best=[g[i],g[j]];c=v;}
    }
    if(!best||total<covered||4*n**3*c<covered**2)throw Error("wedge");
    const h=BigInt(N(...best)),b=bound(covered),[a,s]=factor(h),upperNum=2n*a*den+8n*BigInt(R)**2n*s;
    if(h*BigInt(b.Hden)>BigInt(b.Hnum)||s>BigInt(b.S1num)||BigInt(c)*den>upperNum)throw Error("bound");
    checks.push({tag,covered,k,M,groups:groups.length,total,ordered,best,c,h:String(h),...b});
    allChecks.localWedgeChecks++;
   }
   cases.push({n,R,blocks:row.blocks,family,L:L.map(String),S0:String(S0),coarseS0:String(coarseS0),fullHypothesis:bound(n*n),checks});
  }
 }
 return {cases,allChecks};
}
const fs=require('fs'); const data=JSON.parse(fs.readFileSync(__dirname+'/palette-descent-results.json','utf8')); console.log(JSON.stringify(overlapAudit(data.rows),null,2));
