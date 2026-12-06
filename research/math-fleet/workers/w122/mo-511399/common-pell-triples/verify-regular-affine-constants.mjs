function pairPolynomial() {
 const scalar=x=>[BigInt(x)], R=[0n,1n],L=[1n,1n],J=[-1n,1n];
 function trim(a){while(a.length&&!a.at(-1))a.pop();return a}
 const add=(p,q)=>trim(Array.from({length:Math.max(p.length,q.length)},(_,i)=>(p[i]??0n)+(q[i]??0n)));
 const scale=(p,c)=>trim(p.map(x=>x*BigInt(c)));
 function mul(p,q){if(!p.length||!q.length)return [];const s=Array(p.length+q.length-1).fill(0n);for(let i=0;i<p.length;i++)for(let j=0;j<q.length;j++)s[i+j]+=p[i]*q[j];return trim(s)}
 const sub=(p,q)=>add(p,scale(q,-1));
 function ed(e,f){const a=Array.from({length:Math.max(e.length,f.length)},(_,i)=>add(e[i]??[],f[i]??[]));while(a.length&&!a.at(-1).length)a.pop();return a}
 const es=(e,p)=>e.map(x=>mul(x,p));
 function em(e,f){const s=Array.from({length:e.length+f.length-1},()=>[]);for(let i=0;i<e.length;i++)for(let j=0;j<f.length;j++)s[i+j]=add(s[i+j],mul(e[i],f[j]));return s}
 function exact(p,q){if(!q.length)throw Error('zero polynomial');const s=[],n=q.length-1;while(p.length>=q.length){const off=p.length-q.length,l=p.at(-1);if(l%q[n])throw Error('inexact lead');const c=l/q[n];s[off]=c;for(let j=0;j<=n;j++)p[j+off]-=c*q[j];trim(p)}if(p.length)throw Error('inexact division');return trim(Array.from(s,x=>x??0n))}
 function res(e,f){const m=e.length-1,n=f.length-1,N=m+n;if(m<0||n<0)return [];if(m===0||n===0){let p=scalar(1);for(let k=0;k<(m||n);k++)p=mul(p,m===0?e[0]:f[0]);return p}const t=Array.from({length:N},(_,i)=>Array.from({length:N},(_,j)=>i<n?e[j-i]??[]:f[j-i+n]??[]));let prev=scalar(1);for(let i=0;i<N-1;i++){if(!t[i][i].length){let k=i+1;while(k<N&&!t[k][i].length)k++;if(k===N)return [];[t[i],t[k]]=[t[k],t[i]]}const u=t[i][i];for(let a=i+1;a<N;a++)for(let b=i+1;b<N;b++)t[a][b]=exact(sub(mul(t[a][b],u),mul(t[a][i],t[i][b])),prev);prev=u}return t[N-1][N-1]}
 return {add,sub,scale,mul,exact,res,ed,es,em};
}

function polynomialIntOps(){
 const {add,mul,sub,scale,exact}=pairPolynomial();function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a}
 function primitive(a){if(!a.length)return a;let c=a.reduce(gcd,0n);if(a.at(-1)<0n)c=-c;return a.map(x=>x/c)}
 function pgcd(a,b){a=primitive(a);b=primitive(b);while(b.length){while(a.length>=b.length){const d=a.length-b.length;a=primitive(sub(scale(a,b.at(-1)),Array(d).fill(0n).concat(scale(b,a.at(-1)))))}[a,b]=[b,a]}return a}
 function sf(p){p=primitive(p);let g=pgcd(p,p.slice(1).map((x,i)=>x*BigInt(i+1))),w=exact(p.slice(),g),z=[1n],j=1;while(w.length>1){let y=pgcd(w,g),a=exact(w.slice(),y);if(j%2)z=mul(z,a);w=y;g=exact(g.slice(),y);j++}if(g.length>1)throw Error('Inseparable prime zero');return primitive(z)}
 function divisors(v){v=v<0n?-v:v;let zs=[1n];for(let k=2n;k*k<=v;k+=k===2n?1n:2n){if(v%k)continue;let z=1n,a=[];while(v%k===0n){v/=k;z*=k;a.push(...zs.map(x=>x*z))}zs.push(...a)}return v>1n?[...zs,...zs.map(x=>x*v)]:zs}
 function rootsR(p){p=primitive(p);if(!p.length)throw Error('zero eliminant');while(p.length>1&&!p[0])p.shift();const rs=[];for(let num of divisors(p[0]))for(let den of divisors(p.at(-1))){if(gcd(num,den)>1n)continue;let v=0n,d=1n;for(let i=p.length-1;i>=0;i--){v=v*num+p[i]*d;d*=den}if(!v)rs.push([num,den])}return rs}
 return {primitive,pgcd,sf,rootsR,gcd}
}

function singleSupport(){const {scale,mul,add}=pairPolynomial(),{sf}=polynomialIntOps();const res=[];for(const [e,nums]of [[1,[[3,8]]],[-1,[[2,3],[1,6],[3,2],[7,24]]]])for(const [n,d]of nums){const A=[6n*BigInt(e),9n],B=[8n*BigInt(e),16n],Z=[BigInt(e),12n],C=add(scale(add(A,B),3n),mul(mul(A,B),Z));const F=mul(mul(add([BigInt(d)],scale(A,n)),add([BigInt(d)],scale(B,n))),add([3n*BigInt(d)],scale(C,n)));res.push({e,n,d,core:sf(F).map(String)});}return res}
console.log(JSON.stringify(singleSupport(),null,2));
