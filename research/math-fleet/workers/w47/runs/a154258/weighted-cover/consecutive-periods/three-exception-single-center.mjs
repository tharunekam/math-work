// Run: node three-exception-single-center.mjs
function singleCenter(q,a,b,includeIdentity){
 const m=(q-1)/2,gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a},trim=p=>{while(p.length&&!p.at(-1))p.pop();return p};
 const sub=(u,v)=>trim(Array.from({length:Math.max(u.length,v.length)},(_,i)=>(u[i]??0n)-(v[i]??0n)));
 const D=[[2n],[0n,1n]];for(let i=2;i<=q;i++)D.push(sub([0n,...D[i-1]],D[i-2]));
 let cycl=Array(m+1).fill(0n);cycl[0]=1n;for(let i=1;i<=m;i++)for(let j=0;j<D[i].length;j++)cycl[j]+=D[i][j];if(includeIdentity)cycl=sub([0n,...cycl],cycl.map(x=>2n*x));
 const n=cycl.length-1;function red(z){const v=z.slice();for(let i=v.length-1;i>=n;i--){const x=v[i];for(let j=0;j<=n;j++)v[i-n+j]-=x*cycl[j]}return Array.from({length:n},(_,j)=>v[j]??0n)}
 const pw=[[1n]];for(let i=1;i<=q;i++)pw.push(red([0n,...pw[i-1]]));
 const rem=Array.from({length:n},()=>Array(q+1).fill(0n));a=BigInt(a);b=BigInt(b);
 for(let j=0;j<=m;j++){const t=q-2*j,co=D[q][t]*a**BigInt(j)*b**BigInt(m-j);let binom=1n;
 for(let v=0;v<=t;v++){const c=co*binom*(v%2?-1n:1n);for(let h=0;h<n;h++)rem[h][t-v]+=c*(pw[v][h]??0n);binom=binom*BigInt(t-v)/BigInt(v+1)}}
 const polys=rem.slice(1).map(trim),res=[];
 function det(a){const d=a.length;let prev=1n;for(let k=0;k<d-1;k++){if(!a[k][k]){const z=a.findIndex((r,i)=>i>k&&r[k]);if(z<0)return 0n;[a[k],a[z]]=[a[z],a[k]]}
 for(let i=k+1;i<d;i++)for(let j=k+1;j<d;j++){const x=a[i][j]*a[k][k]-a[i][k]*a[k][j];if(x%prev)throw Error('Bareiss not integral');a[i][j]=x/prev}prev=a[k][k]}return a.at(-1).at(-1)}
 function resultant(P,Q){const d=P.length-1,e=Q.length-1,s=d+e,rows=[];for(const [n,l] of [[P,e],[Q,d]])for(let i=0;i<l;i++){const z=Array(s).fill(0n);for(let j=0;j<n.length;j++)z[i+j]=n[j];rows.push(z)}return det(rows)}
 let G=0n;for(let i=0;i<polys.length;i++)for(let j=0;j<i;j++){const r=resultant(polys[i],polys[j]);G=gcd(G,r);res.push([i+1,j+1,String(r)])}
 const factors=[];let g=G;if(g)for(let p=2n;p*p<=g&&p<=1000000n;p++){let e=0;while(g%p===0n){g/=p;e++}if(e)factors.push([String(p),e])}
 return {q,ratio:[String(a),String(b)],includeIdentity,remainder:polys.map(p=>p.map(String)),resultant_gcd:String(G),small_factors:factors,unfactored:String(g),pairwise_resultants:res}
}
function replay(){
 const out=[];for(const q of [11,13,17,19])for(const incl of [true,false])for(const [a,b] of [[-5,1],[-1,5]]){
  const z=singleCenter(q,a,b,incl);if(z.unfactored!=='1'||z.small_factors.some(([p])=>![2,3,5,q].includes(Number(p))))throw Error('unexpected field');out.push(z)
 }return out
}
console.log(JSON.stringify(replay(),null,2));
