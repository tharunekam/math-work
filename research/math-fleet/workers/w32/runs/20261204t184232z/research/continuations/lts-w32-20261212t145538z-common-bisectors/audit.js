function audit(input){
const abs=x=>x<0n?-x:x,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a},N=([x,y])=>x*x+y*y,mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u],cj=([x,y])=>[x,-y],sub=([x,y],[u,v])=>[x-u,y-v],key=(n,d)=>{const g=gcd(n,d);return n/g+"/"+d/g;};
const G=BigInt(input.G),g=input.gamma.map(BigInt),g2=mul(g,g);let edges=0,witness=0,cert=0,rows=[];
for(const row of input.rows)for(const c of row.cases){const B=c.B.map(z=>z.map(BigInt)),P=B.map(N),m=B.length;
let total=new Set(),within=new Set(),mixed=new Set(),matrix=[];
for(let i=0;i<m;i++){let r=[];for(let j=0;j<m;j++){let a=B[i],b=B[j],p=P[i],q=P[j],d=mul(g2,mul(a,b)),l=key(G*(p+q)+2n*d[0],G*G*p*q),w=key(N([a[0]+b[0],a[1]+b[1]]),G*p*q);mixed.add(l);within.add(w);total.add(l);total.add(w);r.push(l);edges+=2;}matrix.push(r);}
if(total.size!==c.constructed.K||within.size!==c.constructed.within||mixed.size!==c.constructed.mixed)throw Error("palette");
let all=c.I.map(i=>P[i]),L=all.reduce((a,b)=>a/gcd(a,b)*b,1n),H=all.reduce(gcd),U=L/H;
for(const [j,k] of c.J){let D=U/gcd(U,G*P[j]*P[k]),diff=sub(B[j],B[k]);if(N(diff)%(G*D)!==0n)throw Error("weighted secant");
let lock=mul(diff,cj(g));if(lock.some(x=>x%G))throw Error("Gaussian lock");cert++;
for(const i of c.I){if(matrix[i][j]!==matrix[i][k])throw Error("witness");witness++;}}
if(c.control.K-c.constructed.K!==c.I.length*c.J.length)throw Error("exact relative count");
rows.push({n:c.n,pins:c.I.length,pairs:c.J.length,noncommonPinPrimeProduct:String(U),weightedSecantCertificates:c.J.length,allRelativeSavingsAccounted:true,controlDeficit:m*(m+1)-c.control.K});
}
return {kind:"independent direct rational formula and weighted secant audit; research only",rows,edges,witness,cert};
}
const fs=require('fs'); console.log(JSON.stringify(audit(JSON.parse(fs.readFileSync(__dirname+'/tilted.json','utf8'))),null,2));
