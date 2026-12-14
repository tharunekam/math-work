const fs=require('fs');
function angularAudit(cases){
 const N=(x,y)=>x*x-x*y+y*y, sub=(a,b)=>[a[0]-b[0],a[1]-b[1]],det=(a,b)=>a[0]*b[1]-a[1]*b[0],abs=x=>x<0n?-x:x;
 const min=(a,b)=>a<b?a:b,ceil=(a,b)=>(a+b-1n)/b;
 function root(x,k){let l=0n,h=1n;while(h**k<=x)h*=2n;while(l+1n<h){let mid=(l+h)/2n;if(mid**k<=x)l=mid;else h=mid}return l}
 function cap(Q,L,R2,n){if(Q===1n)return n;if(Q*Q>4n*R2||Q*Q>4n*L)return 1n;if(Q**3n>3n*L)return min(n,2n);
  let c=root(290n*L-1n,3n)/Q;return min(n,c<2n?2n:c)}
 let totals={cases:0,edges:0,fibers:0,pairs:0,triples:0,strictSupportBounds:0,strictLabelCaps:0,largeQEdges:0},out=[];
 for(const c of cases){let A=c.A.map(z=>z.map(BigInt)),B=c.B.map(z=>z.map(BigInt)),ps=c.ps.map(BigInt),m=BigInt(A.length),n=BigInt(B.length),R2=A.concat(B).reduce((r,z)=>N(...z)>r?N(...z):r,0n);
  let cache=new Map(),support=new Map(),labs=new Map(),fibers=0,pairs=0,triples=0,strict=0,large=0;
  function getQ(L){if(!cache.has(L))cache.set(L,ps.reduce((q,p)=>L%p===0n?q:q*p,1n));return cache.get(L)}
  for(let a of A){let fs=new Map();for(let b of B){let L=N(...sub(a,b));if(!fs.has(L))fs.set(L,[]);fs.get(L).push(b);labs.set(L,(labs.get(L)||0n)+1n);let Q=getQ(L);support.set(Q,(support.get(Q)||0n)+1n);if(Q>1n&&Q**3n>12n*R2)large++}
   for(let [L,targets] of fs){let Q=getQ(L),k=BigInt(targets.length),c=cap(Q,L,R2,n);fibers++;if(k>c)throw Error("cap");if(Q===1n)continue;
    let old=min(n,((root(4n*R2,2n)/Q+2n)**2n));if(c<old)strict++;
    for(let i=0;i<targets.length;i++)for(let j=i+1;j<targets.length;j++){let v=sub(targets[j],targets[i]);if(v.some(x=>x%Q!==0n)||N(...v)%(Q*Q)!==0n)throw Error("pair");pairs++;
     for(let l=j+1;l<targets.length;l++){let d=det(v,sub(targets[l],targets[i]));if(d===0n||d%Q**3n!==0n||abs(d)>3n*L)throw Error("triple");triples++}}
   }
  }
  if(labs.size!==c.expectedK)throw Error("palette");
  let old=0n,now=0n,qual=0n;
  for(let [Q,E] of support){let sqrt=root(2n*n,2n);if(sqrt*sqrt!==2n*n)sqrt++;
   let base=min(m*n,n+m*sqrt),Rceil=root(R2,2n);if(Rceil*Rceil!==R2)Rceil++;
   if(Q>1n)base=min(base,n+m*(1n+2n*ceil(Rceil,Q)));
   let capNew=min(base,m*cap(Q,4n*R2,R2,n));
   old+=ceil(E,base);now+=ceil(E,capNew);
   if(Q>1n&&Q**3n>12n*R2)qual+=E;
  }
  if(now>BigInt(labs.size)||qual!==BigInt(large))throw Error("lower");
  totals.cases++;totals.edges+=Number(m*n);totals.fibers+=fibers;totals.pairs+=pairs;totals.triples+=triples;totals.strictSupportBounds+=+(now>old);totals.strictLabelCaps+=strict;totals.largeQEdges+=large;
  out.push({id:c.id,n:Number(n),K:labs.size,old:Number(old),new:Number(now),largeQEdges:large,largeQFraction:large/Number(m*n),coreFreeTwoCapLower:Number(ceil(qual,2n*m)),fibers,pairs,triples,strictLabelCaps:strict});
 }
 return {classification:"RESEARCH_ONLY",totals,out}
}
const cases=process.argv.slice(2).flatMap(f=>{let c=JSON.parse(fs.readFileSync(f,'utf8'));if(Array.isArray(c)){if(c[0].trials)return c.flatMap(x=>x.trials.filter(t=>t.best).flatMap(t=>['start','best'].map(k=>({id:'multi-'+x.seed+'-'+x.h+'-'+t.mode+'-'+k,ps:x.ps,A:t[k].A,B:t[k].B,expectedK:t[k].K}))));return c.filter(x=>x.best).map(x=>({id:'antipodal-'+x.seed,ps:x.ps,A:x.best.A,B:x.best.B,expectedK:x.best.K}));}return ['start','control','union','lowOverlap'].map(k=>({id:f+'-'+k,ps:c.ps,A:c[k].A,B:c[k].B,expectedK:c[k].K}))});console.log(JSON.stringify(angularAudit(cases),null,2));
