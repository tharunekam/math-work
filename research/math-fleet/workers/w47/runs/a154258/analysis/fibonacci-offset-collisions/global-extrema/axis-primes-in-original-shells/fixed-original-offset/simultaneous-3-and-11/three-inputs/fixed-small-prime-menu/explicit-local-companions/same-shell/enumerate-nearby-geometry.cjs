function actualNearGeometry(B,cfg,cover) {
 const C=BigInt(B),f=[0n,1n];while(f.at(-1)<C+40n)f.push(f.at(-1)+f.at(-2));
 const groups=cfg.seed_lines.map(([sq,h])=>{const ids=[];for(let i=2;i<f.length;i++){const d=BigInt(h)-(sq?f[i]*f[i]:f[i]);if(C+d<3n)break;if(d&&d%2n===0n)ids.push(i)}return {sq,h,ids}});
 const count=groups.reduce((n,g)=>n+g.ids.length,0);const extras=cfg.extra_displacements.filter(d=>d!==0&&(C+BigInt(d))%2n===1n);
 const ps=new Set(cover.fields.map(x=>x[0]));const prime=[];for(let n=2;n<=4500;n++)if(!prime.some(d=>d*d<=n&&n%d===0)){prime.push(n);ps.add(n)}let residual=extras;
 const hits=[];for(const q of ps){if(!residual.length&&groups.every(g=>!g.ids.length))break;const z=Number(C%BigInt(q)),v=new Uint32Array(f.length);v[1]=1;for(let i=2;i<v.length;i++)v[i]=(v[i-1]+v[i-2])%q;
 let took=0;for(const g of groups){g.ids=g.ids.filter(i=>{const ok=(z+g.h-(g.sq?v[i]*v[i]:v[i]))%q===0;if(ok){const n=C+BigInt(g.h)-(g.sq?f[i]*f[i]:f[i]);if(n===BigInt(q))return true;if(n%BigInt(q)!==0n)throw Error("modular recurrence");took++}return !ok})}
 residual=residual.filter(d=>{const n=C+BigInt(d),ok=n>BigInt(q)&&n%BigInt(q)===0n;if(ok)took++;return !ok});if(took)hits.push([q,took])}
 const left=[...new Set([...groups.flatMap(g=>g.ids.map(i=>String(BigInt(g.h)-(g.sq?f[i]*f[i]:f[i])))),...residual.map(String)])];return{digits:String(C).length,total_line_events:count,total_exceptions:extras.length,matched:hits,left,largest_index:f.length-1}
}
function checkNearUnresolved(C,ds,lim=1200000){C=BigInt(C);const sieve=new Uint8Array(lim+1);sieve.fill(1,2);for(let i=2;i*i<=lim;i++)if(sieve[i])for(let j=i*i;j<=lim;j+=i)sieve[j]=0;const g=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a},blocks=[];let prod=1n,ct=0;for(let i=4501;i<=lim;i++)if(sieve[i]){prod*=BigInt(i);if(++ct===90){blocks.push(prod);prod=1n;ct=0}}if(ct)blocks.push(prod);const positive=[],witness=[];function pow(a,e,n){let r=1n;for(const b of e.toString(2)){r=r*r%n;if(b==="1")r=r*a%n}return r}
for(const s of ds){const n=C+BigInt(s);let known=null;for(const z of blocks){const v=g(n,z);if(v>1n&&v<n){known=["divisor",String(v)];break}}if(!known){for(const a of[2n,3n,5n]){if(pow(a,n-1n,n)!==1n){known=["fermat",String(a)];break}}}if(known)witness.push([s,...known]);else positive.push(s)}return {witness,positive}}
module.exports={actualNearGeometry,checkNearUnresolved};
