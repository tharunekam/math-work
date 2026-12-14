function audit(input) {
 const D=(a,b)=>{let x=a[0]-b[0],y=a[1]-b[1];let v=(2*x-y)**2+3*y*y;if(v%4)throw Error("norm");return v/4;},N=a=>D(a,[0,0]),mod=(x,p)=>(x%p+p)%p,gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),f=(k,r)=>{if(!r)return Infinity;let s=Math.floor(k/r);return r*s*(s-1)/2+(k%r)*s;},choose=k=>k*(k-1)/2;
 const valuation=(v,p)=>{let e=0;while(v%p===0){v/=p;e++;}return e;};
 const marg=(sizes,limit)=>{let a=[0];for(let j=0;j<limit;j++)for(let c of sizes)if(c>j)a.push(j);let out=[0];for(let i=1;i<=Math.min(limit,a.length-1);i++)out.push(out[i-1]+a[i]);return out;};
 let stats={edges:0,fibers:0,products:0,maxFiber:0,valuationStrict:0,occupancyStrict:0,capacityStrict:0,totalStrict:0,newExcludes:0,oldExcludes:0,modularCountOnlyExcludes:0,finiteProductImproves:0,rows:[],witness:null};
 for(let row of input.rows){
  const {A,B,n,ps,qs,roots,sets,radius2}=row,W=[...A,...B],limit=Math.min(n,12);
  if(A.length!==n||B.length!==n||new Set(W.map(z=>z.join(","))).size!==2*n||Math.max(...W.map(N))!==radius2||4*radius2>=ps.reduce((a,b)=>a*b,1))throw Error("geometry");
  for(let i=0;i<ps.length;i++){let p=ps[i],[r,s]=roots[i],[S,T]=sets[i].map(a=>new Set(a));if(S.size!==qs[i]||T.size!==qs[i]||W.some(([x,y])=>S.has(mod(x+r*y,p))===T.has(mod(x+s*y,p))))throw Error("eligibility");}
  let pal=[...new Set(A.flatMap(a=>B.map(b=>D(a,b))))].sort((a,b)=>a-b);stats.edges+=n*n;if(JSON.stringify(pal)!==JSON.stringify(row.palette)||pal.reduce(gcd,0)!==1||ps.some(p=>!pal.some(L=>L%p===0)))throw Error("palette");
  let rowStats={si:row.si,seed:row.seed,n,K:pal.length,previousK:row.previousK,fibers:0,products:0,strict:0,valStrict:0,capStrict:0,maxFiber:0};
  const powers=ps.map(p=>{let v=[1n];for(let j=1;j<=limit*(limit-1)*10;j++)v.push(v[j-1]*BigInt(p));return v;});
  for(let [C,E] of [[A,B],[B,A]])for(let a of C){
   let ds=E.map(b=>D(a,b)),fib=new Map;
   ds.forEach((L,i)=>{if(!fib.has(L))fib.set(L,[]);fib.get(L).push(i)});
   let data=ps.map((p,i)=>{
    let [r,s]=roots[i],[S,T]=sets[i].map(a=>new Set(a)),u=mod(a[0]+r*a[1],p),v=mod(a[0]+s*a[1],p),eligible=Array(p).fill(0);
    for(let x=0;x<p;x++)for(let y=0;y<p;y++)if(S.has(x)!==T.has(y))eligible[mod((x-u)*(y-v),p)]++;
    // Only moduli with at least eight possible positive multiples within the diameter envelope, except p itself.
    let moduli=[p];if(p*p<=Math.floor(4*radius2/8))moduli.push(p*p);
    let levels=moduli.map(M=>{
     let lift=(z)=>{for(let h=z;h<M;h+=p)if(mod(h*h+h+1,M)===0)return h;throw Error("lift");},R=lift(r),S=lift(s),buckets=new Map;
     for(let j=0;j<E.length;j++){let key=ds[j]%M,x=mod(E[j][0]+R*E[j][1],M),y=mod(E[j][0]+S*E[j][1],M);
       if(!buckets.has(key))buckets.set(key,{u:new Map,v:new Map,total:0});let q=buckets.get(key);q.total++;q.u.set(x,(q.u.get(x)||0)+1);q.v.set(y,(q.v.get(y)||0)+1);}
     for(let q of buckets.values()){q.fu=marg([...q.u.values()],limit);q.fv=marg([...q.v.values()],limit);q.ru=q.u.size;q.rv=q.v.size;}
     return {M,buckets};
    });return {eligible,levels};
   });
   for(let [L,indices] of fib){
    let k=indices.length;stats.fibers++;rowStats.fibers++;stats.maxFiber=Math.max(stats.maxFiber,k);rowStats.maxFiber=Math.max(rowStats.maxFiber,k);
    let pv=ps.map(p=>valuation(L,p)),cache=data.map(d=>d.levels.map(({M,buckets})=>buckets.get(L%M)));
    if(cache.some(q=>q.some(x=>!x)))throw Error("missing candidate");
    function lower(t){
     let old=1n,val=1n,uncap=1n,cap=1n,possible=true;
     for(let i=0;i<ps.length;i++){
      let e=pv[i],prior=e?(qs[i]===1?choose(t):f(t,2)):2*f(t,data[i].eligible[L%ps[i]]);
      let vp=e?(qs[i]===1?choose(t)+(e-1)*f(t,2):e*f(t,2)):prior;
      let u=0,c=0;for(let q of cache[i]){u+=f(t,q.ru)+f(t,q.rv);if(t>q.total){possible=false;}else c+=q.fu[t]+q.fv[t];}
      // When a level has insufficient targets, do not use its undefined bounded-collision count.
      old*=powers[i][prior];val*=powers[i][Math.max(prior,vp)];uncap*=powers[i][Math.max(prior,vp,u)];cap*=powers[i][Math.max(prior,vp,u,c)];
     }return {old,val,uncap,cap,possible};
    }
    const upper=t=>{let c=choose(t),h=BigInt(t)**BigInt(t)*BigInt(L)**BigInt(c),d=BigInt(Math.min(4*radius2,4*L))**BigInt(c);return h<d?h:d;};
    if(k>=2){let V=1n;for(let i=0;i<k;i++)for(let j=0;j<i;j++)V*=BigInt(D(E[indices[i]],E[indices[j]]));let b=lower(k);if(!b.possible||V%b.old||V%b.val||V%b.uncap||V%b.cap||V>upper(k))throw Error("actual product certificate");stats.products++;rowStats.products++;}
    let first=[null,null,null,null,null];
    for(let t=k+1;t<=limit;t++){let b=lower(t),U=upper(t);if(b.old>U&&first[0]===null)first[0]=t;if(b.val>U&&first[1]===null)first[1]=t;if(b.uncap>U&&first[2]===null)first[2]=t;if(b.cap>U&&first[3]===null)first[3]=t;if((!b.possible||b.cap>U)&&first[4]===null)first[4]=t;if(first[0]!==null)break;}
    let c=first.map(t=>t===null?limit+1:t);
    if(first[0]!==null)stats.oldExcludes++;
    if(first[4]!==null)stats.newExcludes++;
    if(c[1]<c[0]){stats.valuationStrict++;rowStats.valStrict++;}
    if(c[2]<c[1])stats.occupancyStrict++;
    if(c[3]<c[2]){stats.capacityStrict++;rowStats.capStrict++;}
    if(c[3]<c[0])stats.finiteProductImproves++;
    if(c[4]<c[3])stats.modularCountOnlyExcludes++;
    if(c[4]<c[0]){stats.totalStrict++;rowStats.strict++;}
    if(c[1]<c[0]&&(!stats.witness||c[0]-c[1]>stats.witness.improvement)){let t=c[1],b=lower(t);stats.witness={si:row.si,seed:row.seed,side:C===A?"A":"B",pin:a,L,k,indices,first,improvement:c[0]-c[1],t,old:b.old.toString(),enhanced:b.val.toString(),upper:upper(t).toString(),valuations:pv};}
   }
  }
  stats.rows.push(rowStats);
 }
 return stats;
}
const fs=require('fs');console.log(JSON.stringify(audit(JSON.parse(fs.readFileSync(process.argv[2],'utf8'))),null,2));
