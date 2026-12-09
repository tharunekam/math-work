function replay(input){
 const assert=(x,m)=>{if(!x)throw Error(m)},ps=[...input.small,...input.big].map(BigInt),q=BigInt(input.q),gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a<0n?-a:a},N=z=>z[0]**2n+z[1]**2n,mod=(x,p)=>(x%p+p)%p;
 let pairs=0,checks=0,affineChecks=0,results=[];
 // Choose a root in the opposite order from the generator, then use the exact
 // original Gaussian generator from its norm and smaller real component.
 const pi=ps.map(p=>{let sols=[];for(let x=1n;x*x<p;x++){let y=BigInt(Math.floor(Math.sqrt(Number(p-x*x))));if(x*x+y*y===p)sols.push([x,y])}return sols[0]});
 const divides=(z,g)=>{let p=N(g);return mod(z[0]*g[0]+z[1]*g[1],p)===0n&&mod(z[1]*g[0]-z[0]*g[1],p)===0n};
 const quotient=(z,g)=>{let p=N(g),a=z[0]*g[0]+z[1]*g[1],b=z[1]*g[0]-z[0]*g[1];assert(a%p===0n&&b%p===0n,"quotient");return[a/p,b/p]};
 for(let c of input.cases){
 let [A,B]=[c.A,c.B].map(l=>l.map(a=>({s:a.s,z:a.z.map(BigInt)})));
 let seen=new Set([...A,...B].map(a=>String(a.z)));assert(seen.size===2*c.n&&A.length===B.length&&A.length===c.n,"distinct");
 for(let side=0;side<2;side++)for(let a of side?B:A){
 assert(N(a.z)%q===0n&&mod(a.z[0]+a.z[1],2n)===BigInt(side),"mask"); 
 let s=0;for(let t=0;t<ps.length;t++){let v=pi[t],w=[v[0],-v[1]],left=divides(a.z,v),right=divides(a.z,w);assert(side?right:left,"orientation");if(left&&right)s|=1<<t;
 if(t<5&&c.mode!=="control"){let own=side?w:v,opp=side?v:w,slot=left&&right?opp:own,r=quotient(a.z,slot),target=c.mode==="affine"?1n:0n;assert(divides([r[0]-target,r[1]],slot),"forced nonzero quotient");affineChecks++}
 }assert(s===a.s,"type");
 }
 let counts=new Map(),rows=A.map(()=>new Set()),cols=B.map(()=>new Set()),g=0n,both=0,da=0,db=0,extra=0,shared=0;
 for(let i=0;i<A.length;i++)for(let j=0;j<B.length;j++){
 let a=A[i],b=B[j],k=N(a.z)+N(b.z)-2n*(a.z[0]*b.z[0]+a.z[1]*b.z[1]);assert(k>0n,"positive");
 let ad=false,bd=false;for(let t=0;t<10;t++){let p=ps[t],x=(a.s>>t)&1,y=(b.s>>t)&1;assert((k%p===0n)===(!!(x||y)),"opposite orientation union fingerprint");if(x!==y&&k%(p*p)===0n){if(x)ad=true;else bd=true;if(t<5)extra++}if(x&&y)assert(k%(p*p)===0n,"shared square");checks++}
 assert((a.s&b.s&31)>0&&(a.s&b.s&992)>0,"two blocks");shared++;if(ad)da++;if(bd)db++;if(ad&&bd)both++;
 let label=String(k);counts.set(label,(counts.get(label)||0)+1);rows[i].add(label);cols[j].add(label);g=gcd(g,k);pairs++;
 }
 let minA=Math.min(...rows.map(r=>r.size)),minB=Math.min(...cols.map(r=>r.size));
 assert(counts.size===c.K&&minA===c.minA&&minB===c.minB&&da===c.da&&db===c.db&&both===c.both&&g===1n&&shared===c.shared,"receipt mismatch");
 if(c.mode!=="control")assert(extra===c.exceptions&&both===c.n*c.n,"forced exception");
 results.push({mode:c.mode,n:c.n,K:counts.size,minA,minB,both,dirtyA:da,dirtyB:db,smallExtraIncidences:extra});
 }
 // Exact histogram concentration check, enumerate every triple histogram with
 // size 1..12 in both colors. If cross agreement >1/2, the same residue is
 // the unique mode, and each mode mass is at least the agreement probability.
 let hist=[];for(let n=1;n<=12;n++)for(let a=0;a<=n;a++)for(let b=0;b<=n-a;b++)hist.push([a,b,n-a-b,n]);
 let histPairs=0,strongPairs=0;
 for(let x of hist)for(let y of hist){let s=x[0]*y[0]+x[1]*y[1]+x[2]*y[2],nm=x[3]*y[3];histPairs++;if(2*s>nm){let i=x.slice(0,3).indexOf(Math.max(...x.slice(0,3))),j=y.slice(0,3).indexOf(Math.max(...y.slice(0,3)));assert(i===j&&x[i]*y[3]>=s&&y[j]*x[3]>=s&&2*x[i]>x[3]&&2*y[j]>y[3],"mode");strongPairs++}}
 return {kind:"research-only independent expanded norm and exact Gaussian divisibility replay",pairs,checks,affineChecks,histPairs,strongPairs,results}
}
const fs=require('fs'); console.log(JSON.stringify(replay(JSON.parse(fs.readFileSync(process.argv[2],'utf8'))),null,2));
