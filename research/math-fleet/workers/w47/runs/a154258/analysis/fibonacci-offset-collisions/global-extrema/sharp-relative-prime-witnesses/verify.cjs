function verifySharp(zs){
 function gcd(a,b){while(b){[a,b]=[b,a%b]}return a<0n?-a:a}
 function pow(a,e,n){let v=1n;for(const bit of e.toString(2)){v=v*v%n;if(bit==="1")v=v*a%n}return v}
 const out=[];for(const z of zs){const t=z.t,[m,p,x,y,d]=[z.m,z.p,z.x,z.y,z.d].map(BigInt),seen=new Set(["2"]);function cert(st){if(seen.has(st))return;const n=BigInt(st),row=z.lucas[st];if(n<=2n||!row)throw Error("node");let prod=1n,used=new Set;for(const [ss,e,gs] of row){const q=BigInt(ss),g=BigInt(gs);if(used.has(ss)||q>=n||!Number.isInteger(e)||e<1||g<2n||g>=n)throw Error("Lucas domain");used.add(ss);cert(ss);prod*=q**BigInt(e);if(pow(g,n-1n,n)!==1n||gcd(n,pow(g,(n-1n)/q,n)-1n)!==1n)throw Error("Lucas witness")}if(prod!==n-1n)throw Error("Lucas product");seen.add(st)}
 cert(z.m);cert(z.p);let f=[0n,1n];while(f.length<=2*t+7||f.at(-1)<6n*d)f.push(f.at(-1)+f.at(-2));const fs=f.slice(2),ss=fs.map(x=>x*x),sets=[new Set(fs),new Set(ss)];for(const [j,arr]of [fs,ss].entries())for(let i=1;i<arr.length&&arr[i]-arr[i-1]<=d;i++){if(sets[j].has(arr[i]-d))throw Error("axis")}
 const h=BigInt(z.h),v=BigInt(z.v);function shift(pair){const [a,b]=pair;if(a<2||b<2||!(f[a]%2n||f[b]%2n))throw Error("indices");return f[a]+f[b]**2n}
 if(x!==f[2*t+2]+f[t+3]**2n||y!==f[2*t+5]+1n||d!==y-x||d!==f[t]**2n+1n||d%2n||h!==shift(z.original)||v!==shift(z.alternative)||p+v!==m*m+h||h>2n*m||p===m*m||p%2n!==1n)throw Error("H2");
 if(y*y-25n*y*d+5n*d*d>=0n)throw Error("strict upper bound");let k=0;for(let n=1;n<200;n++){const e=10n**BigInt(n),u=2n*(y*e+d)-25n*d*e;if(u<=0n||u*u<=605n*(d*e)**2n)break;k=n}
 out.push({t,sign:z.sign,root_digits:z.m.length,prime_digits:z.p.length,strict_error_less_than_ten_to_minus:k,lucas_nodes_with_two:seen.size})}return out
}
if(require.main===module)console.log(JSON.stringify(verifySharp(require('./actual-pairs.json'))));
