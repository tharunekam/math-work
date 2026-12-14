const fs=require('fs');
function groupAudit(cases){
 const mod=(x,p)=>(x%p+p)%p, choose2=x=>x*(x-1)/2;
 function cap(m,n,t,e){while(e>0){let a=Math.floor(e/m),r=e%m,b=Math.floor(e/n),s=e%n;if(m*choose2(a)+r*a<=t*choose2(n)&&n*choose2(b)+s*b<=t*choose2(m))return e;e--}return 0}
 const result=[];let totals={cases:0,edges:0,groups:0,strictCapacity:0,strictGroupLower:0,strictCaseLower:0,actualViolations:0};
 for(const c of cases){let {A,B,ps,id}=c,roots=ps.map(p=>Array.from({length:p},(_,i)=>i).filter(i=>mod(i*i+i+1,p)===0));
  const sig=(a,b)=>ps.map((p,i)=>{let x=mod(a[0]-b[0],p),y=mod(a[1]-b[1],p),[r,s]=roots[i];return mod(mod(x+r*y,p)*mod(x+s*y,p),p)});
  let groups=new Map(),cache=new Map();
  function counts(Q){if(cache.has(Q))return cache.get(Q);let make=P=>{let m=new Map();for(let z of P){let k=mod(z[0],Q)+","+mod(z[1],Q);m.set(k,(m.get(k)||0)+1)}return m};let c=[make(A),make(B)];cache.set(Q,c);return c}
  for(let a of A)for(let b of B){let rs=sig(a,b),key=rs.join(","),Q=ps.reduce((v,p,i)=>rs[i]!==0?v*p:v,1);
   if(!groups.has(key))groups.set(key,{Q,edges:0,cells:new Map(),labels:new Set()});let g=groups.get(key);g.edges++;
   let u=mod(a[0],Q)+","+mod(a[1],Q),v=mod(b[0],Q)+","+mod(b[1],Q),k=u+";"+v;
   if(!g.cells.has(k))g.cells.set(k,{u,v,e:0});g.cells.get(k).e++;
   // Independent actual label verification only; not used to form either bound.
   let x=BigInt(a[0])-BigInt(b[0]),y=BigInt(a[1])-BigInt(b[1]),L=((2n*x-y)**2n+3n*y*y)/4n;
   g.labels.add(L.toString());for(let i=0;i<ps.length;i++)if(L%BigInt(ps[i])!==BigInt(rs[i]))throw Error("split residue mismatch")
  }
  let old=0,newb=0,actual=0,strictCap=0,strictLower=0,best=null;
  for(let [key,g] of groups){let [ac,bc]=counts(g.Q),u2v=new Map(),v2u=new Map(),C2=0,C1=0;
   for(let cell of g.cells.values()){let {u,v,e}=cell;if(u2v.has(u)&&u2v.get(u)!==v||v2u.has(v)&&v2u.get(v)!==u)throw Error("not matching");u2v.set(u,v);v2u.set(v,u);let m=ac.get(u),n=bc.get(v);C2+=cap(m,n,2,e);C1+=cap(m,n,g.Q>1?1:2,e)}
   let l2=Math.ceil(g.edges/C2),l1=Math.ceil(g.edges/C1);if(g.labels.size<l1)throw Error("violation");old+=l2;newb+=l1;actual+=g.labels.size;
   strictCap+=+(C1<C2);strictLower+=+(l1>l2);if(l1>l2&&(!best||l1-l2>best.new-best.old))best={key,Q:g.Q,edges:g.edges,C1,C2,old:l2,new:l1,actual:g.labels.size};
  }
  if(actual!==c.expectedK)throw Error("actual K");
  result.push({id,n:A.length,groups:groups.size,old,new:newb,actual,strictCap,strictLower,best});
  totals.cases++;totals.edges+=A.length*B.length;totals.groups+=groups.size;totals.strictCapacity+=strictCap;totals.strictGroupLower+=strictLower;totals.strictCaseLower+=+(newb>old);
 }
 return {classification:"RESEARCH_ONLY",totals,result}
}
const cases=process.argv.slice(2).flatMap(f=>{let c=JSON.parse(fs.readFileSync(f,'utf8'));if(c.witnesses)return c.witnesses.map((w,i)=>({id:'witness-'+i,...w,expectedK:w.K}));return Array.isArray(c)?c.filter(x=>x.best).map(x=>({id:'antipodal-'+x.seed,ps:x.ps,A:x.best.A,B:x.best.B,expectedK:x.best.K})):['start','control','union','lowOverlap'].map(k=>({id:f+'-'+k,ps:c.ps,A:c[k].A,B:c[k].B,expectedK:c[k].K}))}); console.log(JSON.stringify(groupAudit(cases),null,2));
