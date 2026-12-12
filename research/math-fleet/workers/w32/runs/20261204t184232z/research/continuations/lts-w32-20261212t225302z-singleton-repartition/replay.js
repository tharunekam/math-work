function replay(data){
const sq=x=>x*x, gcd=(a,b)=>{while(b){let t=a%b;a=b;b=t}return a}, mod=(a,m)=>(a%m+m)%m;
function coeff(p){let n=p*p;for(let x=1;x*x<n;x+=2){let y=Math.sqrt(n-x*x);if(Number.isInteger(y)&&y>0&&y%2===0&&gcd(x,y)===1)return [BigInt(x),BigInt(y)]}throw Error("coeff")}
function calc(A,B,M){let spectrum=new Map,minA=A.length,minB=B.length,fb=B.map(()=>new Map),g=0n,maxR=0n;
for(let a of [...A,...B]){let z=sq(a[0])+sq(a[1]);if(z>maxR)maxR=z}
let coll=0,maxFiber=1;
for(let a of A){let fa=new Map;for(let j=0;j<B.length;j++){let b=B[j],L=sq(a[0]-b[0])+sq(a[1]-b[1]);if(L%M)throw Error("div");g=gcd(g,L);let key=L/M;spectrum.set(key,1);fa.set(key,(fa.get(key)||0)+1);fb[j].set(key,(fb[j].get(key)||0)+1)}minA=Math.min(minA,fa.size);for(let v of fa.values()){coll+=v*(v-1)/2;maxFiber=Math.max(maxFiber,v)}}
for(let f of fb){minB=Math.min(minB,f.size);for(let v of f.values()){coll+=v*(v-1)/2;maxFiber=Math.max(maxFiber,v)}}
return {n:A.length,K:spectrum.size,minA,minB,maxFiber,coll,sub:maxR<M*M,gcdOverM:String(g/M),maxR2:String(maxR)}}
let fields=0,edges=0,localChecks=0;
for(let r of data.rows){let t=r.ps.length,M=BigInt(r.M),v=r.ps.map((p,i)=>{let [x,y]=coeff(p);if(i%2)[x,y]=[y,x];return [x*M/BigInt(p*p),y*M/BigInt(p*p)]});
let A=[],B=[];for(let c of ["A","B"]){let list=[];for(let j=0;j<t;j++)for(let h=0;h<2;h++){let k=r.assignment[j];if(k===c||k==="X"&&(h===0)===(c==="A")||k==="Y"&&(h===1)===(c==="A"))list.push([j,h])}for(let m=0;m<1<<list.length;m++){let z=[0n,0n];for(let i=0;i<list.length;i++){let [j,h]=list[i];z[h]+=(m>>i&1?1n:-1n)*v[j][h]}(c==="A"?A:B).push(z)}}let s=calc(A,B,M);for(let k of Object.keys(s)){if(s[k]!==r[k])throw Error("row "+r.assignment+" "+k);fields++}edges+=A.length*B.length;
}
for(let r of data.stress){let A=r.A.map(z=>z.map(BigInt)),B=r.B.map(z=>z.map(BigInt)),M=BigInt(r.M),s=calc(A,B,M);for(let k of Object.keys(s)){if(s[k]!==r[k])throw Error("stress "+k);fields++}edges+=9;
let z=B[0],w=B[1],N=sq(z[0]-w[0])+sq(z[1]-w[1]);if(sq(z[0])+sq(z[1])!==sq(w[0])+sq(w[1])||String(N)!==r.expected)throw Error("sharp");for(let [p,k,kind,type] of r.spec){let q=BigInt(p)**BigInt(k),v=0,temp=N;while(temp%BigInt(p)===0n){temp/=BigInt(p);v++}if(v!==(kind==="same"?3*k:kind==="sign"?k:0))throw Error("exp");
let root=0n;for(let i=2n;i<BigInt(p);i++)if((i*i+1n)%BigInt(p)===0n){root=i;break}let m=BigInt(p);while(m<q){let ok=false;for(let i=0n;i<BigInt(p);i++){let r0=root+i*m;if((r0*r0+1n)%(m*BigInt(p))===0n){root=r0;ok=true;break}}if(!ok)throw Error("lift");m*=BigInt(p)}let sp=([x,y])=>[mod(x+root*y,q),mod(x-root*y,q)],sA=A.map(sp),sB=B.map(sp);
for(let a of sA)for(let b of sB){if(mod((a[0]-b[0])*(a[1]-b[1]),q)!==0n)throw Error("split");localChecks++}
let ca=new Set(sA.map(String)).size,cb=new Set(sB.map(String)).size;if(ca!==(type==="A"?1:2)||cb!==(type==="B"?1:type==="A"&&kind==="sign"?3:2))throw Error("type");
}
}
return {fields,edges,localChecks,sharpCases:data.stress.length}
}
console.log(JSON.stringify(replay(require('./results.json')),null,2));
