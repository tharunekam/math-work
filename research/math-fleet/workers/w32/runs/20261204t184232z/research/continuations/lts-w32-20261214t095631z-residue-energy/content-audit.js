function contentAudit(input){
 const D=(a,b)=>{let x=a[0]-b[0],y=a[1]-b[1];return (x+y)**2-3*x*y;},mod=(x,p)=>(x%p+p)%p;
 const C=k=>k*(k-1)/2,F=(k,r)=>{let s=Math.floor(k/r),e=k%r;return (r*s*(s-1))/2+e*s;};
 let stats={fibers:0,products:0,oldStrict:0,valuationStrict:0,contentStrict:0,positiveGap:0,improvedContentWitness:null,rows:[]};
 let factors=new Map;
 function factor(L){if(factors.has(L))return factors.get(L);let x=L,ans=[];for(let p=2;p*p<=x;p++){let e=0;while(x%p===0){e++;x/=p;}if(e)ans.push([p,e]);}if(x>1)ans.push([x,1]);factors.set(L,ans);return ans;}
 for(let row of input.rows){
  let {n,A,B,ps,qs,roots,sets,radius2}=row,lim=Math.min(12,n),rStats={si:row.si,seed:row.seed,n,fibers:0,products:0,contentStrict:0,positiveGap:0};
  for(let [X,Y] of [[A,B],[B,A]])for(let a of X){
   let bins=new Map;for(let b of Y){let L=D(a,b);if(!bins.has(L))bins.set(L,[]);bins.get(L).push(b);}
   const res=ps.map((p,i)=>{
    let [r,s]=roots[i],u=mod(a[0]+r*a[1],p),v=mod(a[0]+s*a[1],p),S=new Set(sets[i][0]),T=new Set(sets[i][1]),counts=new Array(p).fill(0);
    // Enumerate disjoint local strips rather than the whole p-by-p field.
    for(let x of S)for(let y=0;y<p;y++)if(!T.has(y))counts[mod((x-u)*(y-v),p)]++;
    for(let y of T)for(let x=0;x<p;x++)if(!S.has(x))counts[mod((x-u)*(y-v),p)]++;
    return counts;
   });
   for(let [L,ys] of bins){
    let k=ys.length,fac=factor(L),fm=new Map(fac),split=fac.filter(([p,e])=>p%3===1).reduce((s,[p,e])=>s*p**e,1),ns=L/split;
    stats.fibers++;rStats.fibers++;
    let mass=0,w=0,bonus=0;for(let i=0;i<ps.length;i++){let p=ps[i];if(!fm.has(p)){if(!res[i][L%p])throw Error("residue");mass+=Math.log(p);w+=Math.log(p)/res[i][L%p];}else if(qs[i]===1)bonus+=Math.log(p);}
    let gap=w-Math.log(split)/4+bonus/4;
    if(gap>1e-10){stats.positiveGap++;rStats.positiveGap++;if(k*gap>mass+Math.log(k)+1e-7)throw Error("log inequality");}
    function lower(t){
      let old=1n,selected=1n,full=1n;
      for(let i=0;i<ps.length;i++){let p=ps[i],e=fm.get(p)||0,ex=e?(qs[i]===1?C(t):F(t,2)):2*F(t,res[i][L%p]),en=e?(qs[i]===1?C(t)+(e-1)*F(t,2):e*F(t,2)):ex;
       old*=BigInt(p)**BigInt(ex);selected*=BigInt(p)**BigInt(en);full*=BigInt(p)**BigInt(en);}
      for(let [p,e] of fac)if(!ps.includes(p))full*=BigInt(p)**BigInt(e*(p%3===1?F(t,2):C(t)));
      return [old,selected,full];
    }
    function upper(t){let a=BigInt(t)**BigInt(t)*BigInt(L)**BigInt(C(t)),b=BigInt(Math.min(4*radius2,4*L))**BigInt(C(t));return a<b?a:b;}
    if(k>=2){let V=1n;for(let i=0;i<k;i++)for(let j=0;j<i;j++)V*=BigInt(D(ys[i],ys[j]));if(lower(k).some(d=>V%d!==0n)||V>upper(k))throw Error("full factor product");stats.products++;rStats.products++;}
    let first=[null,null,null];for(let t=k+1;t<=lim;t++){let u=upper(t),l=lower(t);for(let j=0;j<3;j++)if(first[j]===null&&l[j]>u)first[j]=t;if(first[0]!==null)break;}
    let cap=first.map(v=>v===null?lim+1:v);
    if(first[0]!==null)stats.oldStrict++;
    if(cap[1]<cap[0])stats.valuationStrict++;
    if(cap[2]<cap[1]){stats.contentStrict++;rStats.contentStrict++;if(!stats.improvedContentWitness||cap[1]-cap[2]>stats.improvedContentWitness.improvement){let t=cap[2],l=lower(t);stats.improvedContentWitness={si:row.si,seed:row.seed,side:X===A?"A":"B",pin:a,actualTargets:ys,L,factorization:fac,split,ns,first,improvement:cap[1]-cap[2],t,lower:l.map(String),upper:upper(t).toString(),localCounts:ps.map((p,i)=>res[i][L%p])};}}
   }
  }
  stats.rows.push(rStats);
 }
 return stats;
}
const fs=require('fs');console.log(JSON.stringify(contentAudit(JSON.parse(fs.readFileSync(process.argv[2],'utf8'))),null,2));
