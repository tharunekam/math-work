import {readFileSync} from 'node:fs';
function auditScope(s){
 const P=[];for(let y=-s.R;y<=s.R;y++)for(let x=-s.R;x<=s.R;x++)if(x*x+y*y<=s.R*s.R)P.push([x,y]);
 const all=P.map((_,i)=>i),N=P.length;
 const roots=s.blocks.map(b=>b.map(p=>[p,Array.from({length:p},(_,i)=>i).find(i=>(i*i+1)%p===0)]));
 const edge=(a,b)=>a[0]!==b[0]||a[1]!==b[1]?roots.every(B=>B.some(([p,t])=>((a[0]-b[0])+t*(a[1]-b[1]))%p===0||((a[0]-b[0])-t*(a[1]-b[1]))%p===0)):false;
 const mat=P.map(a=>Uint8Array.from(P,b=>edge(a,b)?1:0));
 const sq=(a,b)=>{let x=BigInt(a[0]),y=BigInt(a[1]),u=BigInt(b[0]),v=BigInt(b[1]);return x*x+y*y+u*u+v*v-2n*(x*u+y*v)};
 function gcd(a,b){while(b){let t=a%b;a=b;b=t}return a}
 let edgeChecks=0;for(let i=0;i<N;i++)for(let j=0;j<N;j++){let q=sq(P[i],P[j]);let should=q!==0n&&s.blocks.every(B=>B.some(p=>q%BigInt(p)===0n));if(Boolean(mat[i][j])!==should)throw Error("edge");edgeChecks++}
 function test(k,primitive){
   let nodes=0,leaves=0,trims=0;
   function rec(A,B,start){
    nodes++;
    if(A.length===k){leaves++;if(!primitive)return true;
     let gs=B.map(j=>A.reduce((g,i)=>gcd(g,sq(P[i],P[j])),0n));
     function choose(pos,left,g){trims++;if(left===0)return g===1n;if(gs.length-pos<left)return false;if(g===1n)return true;
      for(let i=pos;i<=gs.length-left;i++)if(choose(i+1,left-1,gcd(g,gs[i])))return true;return false}
     return choose(0,k,0n)}
    for(let i=start;i<=N-(k-A.length);i++){let C=B.filter(j=>mat[i][j]);if(C.length>=k&&rec([...A,i],C,i+1))return true}return false
   }
   let exists=rec([],all,0);return {k,primitive,exists,nodes,leaves,trims}
 }
 const queries=[];let a=s.maxBalancedAtLeastK,b=s.maxPrimitiveBalancedAtLeastK;
 if(a!==null){queries.push(test(a,false),test(a+1,false));if(!queries[0].exists||queries[1].exists)throw Error("ordinary max")}
 else{queries.push(test(s.k,false));if(queries.at(-1).exists)throw Error("ordinary empty")}
 if(b!==null){queries.push(test(b,true));if(!queries.at(-1).exists)throw Error("primitive exists");if(a>b){queries.push(test(b+1,true));if(queries.at(-1).exists)throw Error("primitive max")}}
 else if(a!==null){queries.push(test(s.k,true));if(queries.at(-1).exists)throw Error("primitive empty")}
 let witnessPairs=0;
 if(s.witness){let {A,B,hist,palette}=s.witness;let seen=new Set([...A,...B].map(x=>x.join(",")));if(seen.size!==2*b||A.length!==b||B.length!==b)throw Error("distinct");let h={},g=0n;
  for(let u of A)for(let v of B){if(!edge(u,v))throw Error("witness edge");let q=sq(u,v);g=gcd(g,q);h[q]=(h[q]||0)+1;witnessPairs++}
  if(g!==1n||Object.keys(h).length!==palette||JSON.stringify(h)!==JSON.stringify(hist))throw Error("histogram");
 }
 return {blocks:s.blocks,R:s.R,k:s.k,edgeChecks,queries,witnessPairs};
}
const results=JSON.parse(readFileSync(new URL('./exact-disk-results.json',import.meta.url),'utf8'));
console.log(JSON.stringify(results.map(auditScope),null,2));
