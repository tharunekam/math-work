// Node 18+, no dependencies. Exact finite research experiment.
function experiment(){
 const mod=(a,p)=>((a%p)+p)%p, gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a}, key=z=>z.join(",");
 const pc=x=>x.toString(2).replace(/0/g,"").length;
 // Enumerate every maximal antipodal-free binary code in four slots.
 const codes=[];let impossible=0;
 for(let m=0;m<256;m++){const C=Array.from({length:8},(_,i)=>m>>i&1?15^i:i);
  const templates=Array.from({length:16},(_,t)=>t).filter(t=>C.every(a=>C.every(b=>((~(a^t)&~(b^t))&15)!==0)));
  if(!templates.length){impossible++;codes.push(C)}
 }
 function mul([a,b],[c,d]){return [a*c-b*d,a*d+b*c]}
 function prime(p){for(let x=1;x*x<p;x++){let y=Math.sqrt(p-x*x);if(Number.isInteger(y))return [BigInt(x),BigInt(y)]}throw Error("split")}
 function root(p,[a,b]){for(let s=0n;s<BigInt(p);s++)if(mod(a+s*b,BigInt(p))===0n)return Number(s);throw Error("root")}
 function crt(rs,ps){let a=0n,M=1n;for(let i=0;i<ps.length;i++){let p=BigInt(ps[i]),j=0n;while(mod(a+M*j,p)!==BigInt(rs[i]))j++;a+=M*j;M*=p}return a}
 function round(a,p){return a>=0n?(2n*a+p)/(2n*p):-round(-a,p)}
 function norm(z){return z[0]*z[0]+z[1]*z[1]}
 function histogram(A,B){let H=new Map();for(let a of A)for(let b of B){let d=(a[0]-b[0])**2+(a[1]-b[1])**2;if(!Number.isSafeInteger(d)||d<=0)throw Error("unsafe or overlap");H.set(d,(H.get(d)||0)+1)}return H}
 // Exact template cover test: choose one residue per oriented slot to cover ALL edges, not just code labels.
 function template(A,B,ps,ss){
  const pairs=[];const ra=A.map(([x,y])=>ps.flatMap((p,j)=>[mod(x+ss[j]*y,p),mod(x-ss[j]*y,p)])),rb=B.map(([x,y])=>ps.flatMap((p,j)=>[mod(x+ss[j]*y,p),mod(x-ss[j]*y,p)]));
  for(const a of ra)for(const b of rb){let E=[];for(let j=0;j<a.length;j++)if(a[j]===b[j])E.push([j,a[j]]);if(!E.length)throw Error("uncovered");pairs.push(E)}
  let nodes=0;function visit(Q){nodes++;let best=null;for(const e of pairs){if(e.some(([j,v])=>Q[j]===v))continue;let x=e.filter(([j])=>Q[j]===undefined);if(!x.length)return false;if(!best||x.length<best.length)best=x;if(best.length===1)break}
   if(!best)return true;for(const [j,v] of best){Q[j]=v;if(visit(Q))return true;delete Q[j]}return false}
  let ok=visit([]);return {ok,nodes}
 }
 const scopes=[[[5,13,17,29],[41,53,61,73]],[[5,13,17,29],[101,109,113,137]],[[5,17,29,37],[101,109,137,149]]];
 let all=[],records=[],pairsChecked=0;
 for(const blocks of scopes){let ps=blocks.flat(),gs=ps.map(prime),ss=ps.map((p,i)=>root(p,gs[i])),G=gs.reduce(mul,[1n,0n]),P=norm(G);
  for(let n of [32,64,128]){let best=null;
   for(let trial=0;trial<12;trial++){
    let C=codes[(trial*17+3)%codes.length],D=codes[(trial*29+7)%codes.length],candidates=[];
    for(let a of C)for(let b of D){let t=a|(b<<4);
     let rs=ps.map((p,j)=>mod((trial+1)*(j+3)+(t>>j&1)*(1+(trial*3+j)%(p-1)),p));
     let x=crt(rs,ps);let q=[round(x*G[0],P),round(-x*G[1],P)],w=mul(q,G),z=[x-w[0],-w[1]];
     for(let i=-2;i<=2;i++)for(let j=-2;j<=2;j++){let u=mul([BigInt(i),BigInt(j)],G),v=[Number(z[0]+u[0]),Number(z[1]+u[1])];if(v.some(k=>!Number.isSafeInteger(k)))throw Error("coord");candidates.push(v)}
    }
    candidates.sort((a,b)=>norm(a)-norm(b)||a[0]-b[0]||a[1]-b[1]);
    let A=[],B=[];for(let i=0;i<n;i++){A.push(candidates[2*i]);B.push(candidates[2*i+1])}
    let H=histogram(A,B),g=[...H.keys()].reduce(gcd,0);pairsChecked+=n*n;
    // Independent BigInt dot-product recount on every pair.
    let H2=new Map();for(const a of A)for(const b of B){let [x,y]=a.map(BigInt),[u,v]=b.map(BigInt),d=x*x+y*y+u*u+v*v-2n*(x*u+y*v);if(d<=0n||!blocks.every(ps=>ps.some(p=>d%BigInt(p)===0n)))throw Error("audit");let k=Number(d);H2.set(k,(H2.get(k)||0)+1)}
    if(H2.size!==H.size||[...H].some(([d,k])=>H2.get(d)!==k))throw Error("histogram");
    let tests=blocks.map((ps,i)=>template(A,B,ps,ss.slice(i*4,i*4+4)));
    let row={blocks,n,trial,K:H.size,g,tests,R2:Math.max(...A.concat(B).map(norm)),P:String(P)};all.push(row);
    if(g===1&&tests.every(x=>!x.ok)&&(!best||H.size<best.K))best={...row,A,B,hist:[...H].sort((a,b)=>a[0]-b[0]),C,D,ss};
   }
   if(best)records.push(best)
  }
 }
 return {impossible,codeCount:codes.length,trials:all.length,pairsChecked,all,records}
}
console.log(JSON.stringify(experiment(),null,2));
