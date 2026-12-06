// Node 18+, no dependencies.
const s=require('./sparse-code-results.json');
function audit(s){
 let summary={},families=0;const B=Array.from({length:16},(_,j)=>Array.from({length:4},(_,i)=>Math.floor(j/2**i)%2));
 // Enumerate all subsets of sixteen words (rather than the ternary choice recursion).
 for(let mask=0;mask<65536;mask++){let C=[];for(let i=0;i<16;i++)if(mask>>i&1)C.push(i);
  if(C.some(a=>C.includes(15-a)))continue;families++;
  if(!C.length||B.some(t=>C.every(a=>C.every(b=>t.some((x,j)=>B[a][j]===x&&B[b][j]===x)))))continue;
  let k=0;for(let i=0;i<81;i++){let v=Array.from({length:4},(_,j)=>Math.floor(i/3**j)%3-1);if(C.some(a=>C.some(b=>v.every((x,j)=>B[a][j]-B[b][j]===x))))k++}
  let n=C.length;if(!summary[n])summary[n]={count:0,min:k,max:k};let z=summary[n];z.count++;z.min=Math.min(k,z.min);z.max=Math.max(k,z.max)
 }
 if(families!==6561||JSON.stringify(summary)!==JSON.stringify(s.summary))throw Error("enumeration");
 let pairs=0,witnesses=0;
 const mod=(a,p)=>(a%p+p)%p,gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a};
 for(let r of s.records){let A=r.A.map(z=>z.map(BigInt)),B=r.B.map(z=>z.map(BigInt)),H=new Map(),g=0n;
  if(A.length!==r.n||B.length!==r.n||new Set(r.A.concat(r.B).map(z=>z.join(","))).size!==2*r.n)throw Error("size");
  for(const [x,y] of A)for(const [u,v] of B){let d=(x-u)**2n+(y-v)**2n;if(!r.blocks.every(ps=>ps.some(p=>d%BigInt(p)===0n)))throw Error("coverage");g=gcd(g,d);let k=Number(d);H.set(k,(H.get(k)||0)+1);pairs++}
  if(g!==1n||H.size!==r.K||H.size!==r.hist.length||r.hist.some(([d,k])=>H.get(d)!==k))throw Error("histogram");
  for(let k=0;k<2;k++){let [w,z]=r.w[k];if(w.slot!==z.slot||w.value===z.value)throw Error("conflict");
   for(let v of [w,z]){let [x,y]=A[v.i],[u,t]=B[v.j],matches=[];for(let j=0;j<4;j++){let p=BigInt(r.blocks[k][j]),a=BigInt(r.ss[4*k+j]);if(mod(a*a+1n,p)!==0n)throw Error("root");for(let sign of [1n,-1n]){if(mod(x+sign*a*y,p)===mod(u+sign*a*t,p))matches.push([j*2+(sign===-1n?1:0),Number(mod(x+sign*a*y,p))])}}
    if(matches.length!==1||matches[0][0]!==v.slot||matches[0][1]!==v.value)throw Error("witness");
   }witnesses++;
  }
 }
 return {families,summary,pairs,witnesses,records:s.records.length}
}
console.log(JSON.stringify(audit(s),null,2));
