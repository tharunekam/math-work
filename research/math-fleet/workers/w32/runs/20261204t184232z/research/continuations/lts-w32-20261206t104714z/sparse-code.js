// Node 18+, no dependencies.
function sparseExperiment(){
 const mod=(a,p)=>(a%p+p)%p,gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a},norm=z=>z[0]*z[0]+z[1]*z[1];
 let codes=[],summary={};
 function search(C,i){
  if(i<8){search(C,i+1);search([...C,i],i+1);search([...C,15-i],i+1);return}
  if(!C.length||Array.from({length:16},(_,t)=>t).some(t=>C.every(a=>C.every(b=>(~(a^t)&~(b^t)&15)!==0))))return;
  let S=new Set();for(let a of C)for(let b of C)S.add([0,1,2,3].map(i=>(a>>i&1)-(b>>i&1)).join(","));
  let n=C.length,k=S.size;if(!summary[n])summary[n]={count:0,min:k,max:k};let x=summary[n];x.count++;x.min=Math.min(k,x.min);x.max=Math.max(k,x.max);if(n===4)codes.push(C)
 }search([],0);
 function mul([a,b],[c,d]){return [a*c-b*d,a*d+b*c]}
 function prime(p){for(let x=1;x*x<p;x++){let y=Math.sqrt(p-x*x);if(Number.isInteger(y))return [BigInt(x),BigInt(y)]}throw Error("prime")}
 function crt(rs,ps){let a=0n,M=1n;for(let i=0;i<ps.length;i++){let p=BigInt(ps[i]),j=0n;while(mod(a+M*j,p)!==BigInt(rs[i]))j++;a+=M*j;M*=p}return a}
 function round(a,p){return a>=0n?(2n*a+p)/(2n*p):-round(-a,p)}
 function histogram(A,B){let H=new Map();for(let a of A)for(let b of B){let d=(a[0]-b[0])**2+(a[1]-b[1])**2;if(!Number.isSafeInteger(d)||d<=0)throw Error("bad norm");H.set(d,(H.get(d)||0)+1)}return H}
 function cert(A,B,ps,ss){let seen=new Map();
  const ra=A.map(([x,y])=>ps.flatMap((p,i)=>[mod(x+ss[i]*y,p),mod(x-ss[i]*y,p)])),rb=B.map(([x,y])=>ps.flatMap((p,i)=>[mod(x+ss[i]*y,p),mod(x-ss[i]*y,p)]));
  for(let i=0;i<A.length;i++)for(let j=0;j<B.length;j++){let E=[];for(let l=0;l<2*ps.length;l++)if(ra[i][l]===rb[j][l])E.push(l);
   if(E.length===1){let slot=E[0],value=ra[i][slot],prev=seen.get(slot);if(prev&&prev.value!==value)return [prev,{i,j,slot,value}];seen.set(slot,{i,j,slot,value})}}
  return null
 }
 let scopes=[[[5,13,17,29],[41,53,61,73]],[[5,13,17,29],[101,109,113,137]],[[5,17,29,37],[101,109,137,149]]],records=[],decisions=[],pairs=0;
 function check(A,B,blocks,ss,H){let V=new Map(),g=0n;for(let a of A)for(let b of B){let [x,y]=a.map(BigInt),[u,v]=b.map(BigInt),d=x*x+y*y+u*u+v*v-2n*(x*u+y*v);if(d<=0n||!blocks.every(ps=>ps.some(p=>d%BigInt(p)===0n)))throw Error("coverage");let k=Number(d);V.set(k,(V.get(k)||0)+1);g=gcd(g,d);pairs++}if(H.size!==V.size||[...H].some(([d,k])=>V.get(d)!==k))throw Error("hist");return {g:Number(g),w:blocks.map((ps,i)=>cert(A,B,ps,ss.slice(i*4,i*4+4)))}}
 for(let blocks of scopes){let ps=blocks.flat(),gs=ps.map(prime),ss=ps.map((p,i)=>{let [x,y]=gs[i];for(let r=0;r<p;r++)if(mod(x+BigInt(r)*y,BigInt(p))===0n)return r;throw Error("root")}),G=gs.reduce(mul,[1n,0n]),P=G[0]**2n+G[1]**2n;
  for(let n of [32,64,128]){let best=null;
   for(let trial=0;trial<12;trial++){
    let C=codes[(trial*7+1)%codes.length],D=codes[(trial*11+2)%codes.length],pool=[];
    for(let a of C)for(let b of D){let t=a|(b<<4),rs=ps.map((p,j)=>mod((trial+1)*(j+3)+(t>>j&1)*(1+(trial*3+j)%(p-1)),p)),x=crt(rs,ps),q=[round(x*G[0],P),round(-x*G[1],P)],w=mul(q,G),z=[x-w[0],-w[1]];
     for(let i=-4;i<=4;i++)for(let j=-4;j<=4;j++){let u=mul([BigInt(i),BigInt(j)],G),v=[Number(z[0]+u[0]),Number(z[1]+u[1])];pool.push(v)}
    }
    pool.sort((a,b)=>norm(a)-norm(b)||a[0]-b[0]||a[1]-b[1]);let A=[],B=[];for(let i=0;i<n;i++){A.push(pool[2*i]);B.push(pool[2*i+1])}
    let H=histogram(A,B),{g,w}=check(A,B,blocks,ss,H),row={blocks,n,trial,K:H.size,g,witness:w.every(Boolean),C,D};decisions.push(row);if(g===1&&w.every(Boolean)&&(!best||H.size<best.K))best={...row,A,B,pool:pool.slice(0,3*n),w}
   }
   if(!best)continue;
   // One pass of complete-palette greedy exchanges. Freeze the two witnesses in each block
   // (both endpoints) so the final mask still has no template. Keep initial witnesses valid.
   let {A,B,pool,w}=best,H=histogram(A,B),fixed=[new Set(),new Set()];
   for(const z of w.flat()){fixed[0].add(z.i);fixed[1].add(z.j)}
   const keys=z=>z.join(","),used=new Set([...A,...B].map(keys));
   for(let side=0;side<2;side++){let C=side?B:A,D=side?A:B;
    for(let i=0;i<C.length;i++){if(fixed[side].has(i))continue;let old=C[i],choice=old,K=H.size;
     const ds=z=>D.map(a=>(a[0]-z[0])**2+(a[1]-z[1])**2),add=(v,delta)=>{for(let d of v){let x=(H.get(d)||0)+delta;if(x)H.set(d,x);else H.delete(d)}};
     add(ds(old),-1);for(let z of pool){if(used.has(keys(z)))continue;let d=ds(z);add(d,1);if(H.size<K){K=H.size;choice=z}add(d,-1)}add(ds(choice),1);used.delete(keys(old));used.add(keys(choice));C[i]=choice;
    }}
   let verify=check(A,B,blocks,ss,H);if(verify.g!==1||!verify.w.every(Boolean))throw Error("final");
   let {pool:ignored,...row}=best;records.push({...row,A,B,seed:best.K,K:H.size,g:verify.g,w:verify.w,hist:[...H].sort((a,b)=>a[0]-b[0]),ss,P:String(P)})
  }
 }
 return {summary,decisions,records,pairs}
}
console.log(JSON.stringify(sparseExperiment(),null,2));
