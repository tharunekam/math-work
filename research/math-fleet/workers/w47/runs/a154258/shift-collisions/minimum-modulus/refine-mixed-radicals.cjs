function fixedMixedCovers(modulus,ps,end=480,all=true){
 const F=[0n,1n];for(let t=2;t<=2*end;t++)F.push(F[t-1]+F[t-2]);
 const ds=[9n,14n,17n,22n,30n,59n];for(let t=6;t<=end;t++){ds.push(F[t]**2n+F[2*t-1]);if(t%3===1)ds.push(F[t]**2n+F[2*t-3])}
 const N=ds.length,W=Math.ceil(N/32),opts=[];for(let p of ps){let by=new Map();for(let i=0;i<N;i++){let r=Number(ds[i]%BigInt(p)),o=by.get(r);if(!o){o={r,w:new Int32Array(W),n:0};by.set(r,o)}o.w[i>>>5]|=1<<(i%32);o.n++}opts.push([...by.values()].sort((a,b)=>b.n-a.n))}
 function pop(x){x-=x>>>1&0x55555555;x=(x&0x33333333)+(x>>>2&0x33333333);return Math.imul((x+(x>>>4))&0x0f0f0f0f,0x01010101)>>>24}
 function hit(u,o){let x=0;for(let i=0;i<W;i++)x+=pop(u[i]&o.w[i]);return x}
 let nodes=0,rows=[],choices=[];function solve(u,n,avail){nodes++;if(!n){rows.push([...choices].sort((a,b)=>a[0]-b[0]));return true}if(!avail.length)return false;
 const caps=[];let sum=0;for(let j of avail){let mx=0;for(let o of opts[j]){if(o.n<=mx)break;mx=Math.max(mx,hit(u,o))}caps[j]=mx;sum+=mx}if(sum<n)return false;
 let best=-1,ls=null;for(let j of avail){let need=n-sum+caps[j],sel=[];if(need<=0)sel.push(null);
 for(let o of opts[j]){if(o.n<Math.max(1,need))break;let score=hit(u,o);if(score>=Math.max(1,need))sel.push([o,score]);if(ls&&sel.length>=ls.length)break}
 if(!sel.length)return false;if(!ls||sel.length<ls.length){ls=sel;best=j;if(ls.length===1)break}}
 let rest=avail.filter(j=>j!==best),yes=false;for(let pair of ls){if(!pair){yes=solve(u,n,rest)||yes;}else{const [o,c]=pair;choices.push([ps[best],o.r]);yes=solve(u.map((x,j)=>x&~o.w[j]),n-c,rest)||yes;choices.pop()}if(yes&&!all)return true}return yes}
 const u=new Int32Array(W);u.fill(-1);if(N%32)u[W-1]=2**(N%32)-1;solve(u,N,ps.map((_,j)=>j));return {modulus,ps,end,sample:N,nodes,rows}
}
function primeFactors(n) {
  const results=[];
  for(let q=3;q*q<=n;q+=2)if(n%q===0){n/=q;results.push(q)}
  if(n>1)results.push(n);
  return results;
}
const catalogue=require("./mixed-radical-shortlist.json");
const radicals=catalogue.branches.flatMap(b=>b.radicals).sort((a,b)=>a-b);
const results=radicals.map(m=>fixedMixedCovers(m,primeFactors(m),480,true));
const survivors=results.filter(r=>r.rows.length);
if(results.length!==69 || survivors.length!==1 || survivors[0].modulus!==23329213966905 ||
    survivors[0].rows.length!==1 || survivors[0].rows[0].length!==10)throw Error("minimum verification failed");
console.log(JSON.stringify(results,null,2));
