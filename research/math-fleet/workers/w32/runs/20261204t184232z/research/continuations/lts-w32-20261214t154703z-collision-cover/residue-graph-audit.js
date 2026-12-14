const fs=require('fs');
function audit(cases){
 const mod=(x,q)=>(x%q+q)%q, norm=(x,y)=>x*x-x*y+y*y, key=(z,q)=>`${mod(z[0],q)},${mod(z[1],q)}`;
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 function choose2(x){return x*(x-1)/2}
 function minWedge(E,k){let q=Math.floor(E/k),r=E%k;return k*choose2(q)+r*q}
 function cap(m,n,t){let l=0,h=m*n;while(l<h){let mid=Math.ceil((l+h)/2);if(minWedge(mid,m)<=t*choose2(n)&&minWedge(mid,n)<=t*choose2(m))l=mid;else h=mid-1}return l}
 let out=[],all={edges:0,labels:0,matchedCells:0,strictVsProduct:0,strictVsTwoCommon:0,strictIntegerBounds:0,actualC4:0,nondividingLabels:0,checkedSharedTargetPairs:0};
 for(const c of cases){let {A,B,ps,id}=c, Ls=new Map(),cells=new Map();
  for(let i=0;i<A.length;i++)for(let j=0;j<B.length;j++){let x=A[i][0]-B[j][0],y=A[i][1]-B[j][1],L=norm(x,y);if(!Number.isSafeInteger(L)||L<=0||BigInt(L)!==(BigInt(2*x-y)**2n+3n*BigInt(y)**2n)/4n)throw Error("norm");if(!Ls.has(L))Ls.set(L,[]);Ls.get(L).push([i,j])}
  if(Ls.size!==c.expectedK)throw Error("palette");let sums=[0,0,0],strict1=0,strict2=0,nondiv=0,cellcount=0,edgechecks=0,maxDelta=0,certificate=null;
  for(const [L,edges] of Ls){let Q=ps.filter(p=>L%p!==0).reduce((a,p)=>a*p,1);if(Q>1)nondiv++;
   if(!cells.has(Q)){let a=new Map(),b=new Map();for(let x of A){let k=key(x,Q);a.set(k,(a.get(k)||0)+1)}for(let x of B){let k=key(x,Q);b.set(k,(b.get(k)||0)+1)}cells.set(Q,[a,b])}
   let [ac,bc]=cells.get(Q),matched=new Map(),reverse=new Map(),adj=new Map();
   for(let [i,j] of edges){let a=key(A[i],Q),b=key(B[j],Q);if(matched.has(a)&&matched.get(a)!==b||reverse.has(b)&&reverse.get(b)!==a)throw Error("matching");matched.set(a,b);reverse.set(b,a);if(!adj.has(j))adj.set(j,[]);adj.get(j).push(i)}
   let seen=new Map();
   for(let [j,ii] of adj)for(let a=0;a<ii.length;a++)for(let b=a+1;b<ii.length;b++){let k=[ii[a],ii[b]].sort((u,v)=>u-v).join(",");let v=(seen.get(k)||0)+1;seen.set(k,v);if(v>(Q>1?1:2))throw Error("common-neighbor violation");edgechecks++}
   let E0=0,E2=0,E1=0;for(let [a,b] of matched){let m=ac.get(a),n=bc.get(b);E0+=m*n;E2+=cap(m,n,2);E1+=cap(m,n,Q>1?1:2);cellcount++}
   if(edges.length>E1)throw Error("cap");if(E1<E0)strict1++;if(E1<E2){strict2++;if(E2-E1>maxDelta){maxDelta=E2-E1;certificate={L,Q,actual:edges.length,E0,E2,E1,cellPairs:[...matched].map(([a,b])=>[a,b,ac.get(a),bc.get(b)])}}}
   [E0,E2,E1].forEach((e,k)=>sums[k]+=edges.length/e);
  }
  let ceil=sums.map(v=>Math.ceil(v-1e-9));all.edges+=A.length*B.length;all.labels+=Ls.size;all.matchedCells+=cellcount;all.strictVsProduct+=strict1;all.strictVsTwoCommon+=strict2;all.strictIntegerBounds+=+(ceil[2]>ceil[1]);all.nondividingLabels+=nondiv;all.checkedSharedTargetPairs+=edgechecks;
  out.push({id,n:A.length,K:Ls.size,nondiv,cellcount,strict1,strict2,ceil,sums,edgechecks,certificate});
 }
 // explicit sharp path with all primes active, primitive.
 let witnesses=[];
 for(let ps of [[7],[7,13],[7,13,109],[7,13,19,109,127]]){let Q=ps.reduce((a,p)=>a*p,1);
  // choose a having projections (0,-1) at every selected p, use simple CRT brute modular each coordinate.
  function crt(rs){let x=0,m=1;for(let i=0;i<ps.length;i++){let p=ps[i];while(mod(x,p)!==rs[i])x+=m;m*=p}return x}
  let xs=[],ys=[];for(let p of ps){let r=Array.from({length:p},(_,i)=>i).filter(i=>(i*i+i+1)%p===0);let y=Array.from({length:p},(_,i)=>i).find(i=>mod((r[1]-r[0])*i,p)===p-1);ys.push(y);xs.push(mod(-r[0]*y,p))}
  let a=[crt(xs),crt(ys)],v=[1,Q],w=[1-Q,-Q],add=(u,v)=>u.map((x,i)=>x+v[i]),sub=(u,v)=>u.map((x,i)=>x-v[i]),b=add(a,v),a2=sub(b,w),b2=add(a2,v),A=[a,a2,[0,0]],B=[b,b2,[Q,0]];
  let matrix=A.map(u=>B.map(v=>norm(...sub(u,v))));let L=Q*Q-Q+1,L2=7*Q*Q-Q+1;
  if(matrix[0][0]!==L||matrix[1][0]!==L||matrix[1][1]!==L||matrix[0][1]!==L2||new Set(A.concat(B).map(x=>x.join(","))).size!==6||matrix.flat().reduce(gcd)!==1||ps.some(p=>!matrix.flat().some(L=>L%p===0)||!matrix.flat().some(L=>L%p!==0)))throw Error("witness");
  witnesses.push({ps,Q,A,B,matrix,L,L2,K:new Set(matrix.flat()).size,primitive:1,sharpCap:cap(2,2,1)});
 }
 return {classification:"RESEARCH_ONLY",all,out,witnesses};
}
const cases=process.argv.slice(2).flatMap(f=>{const c=JSON.parse(fs.readFileSync(f,'utf8'));return Array.isArray(c)?c.filter(x=>x.best).map(x=>({id:`antipodal-${x.seed}`,ps:x.ps,A:x.best.A,B:x.best.B,expectedK:x.best.K})):['start','control','union','lowOverlap'].map(k=>({id:f+'-'+k,ps:c.ps,A:c[k].A,B:c[k].B,expectedK:c[k].K}))});console.log(JSON.stringify(audit(cases),null,2));
