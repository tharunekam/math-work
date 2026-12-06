function isqrt(n) {
  if (n < 0n) throw Error("negative radicand");
  if (n < 2n) return n;
  let y = 1n << BigInt((n.toString(2).length + 1) >> 1);
  for (;;) {
    const z = (y + n / y) >> 1n;
    if (z >= y) return y;
    y = z;
  }
}
function square(n) { const q = isqrt(n); return q*q === n; }
function gcd(a,b) { while (b) [a,b]=[b,a%b]; return a<0n ? -a : a; }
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

function pronicOrbits(){const {add,mul,scale}=pairPolynomial();
 const t=[0n,1n,1n],t2=mul(t,t),t3=mul(t2,t);
 const C=add([-1n],add(t,add(scale(t2,8),scale(t3,16)))),H=add([-1n],add(scale(t,-1),scale(t2,4)));
 const M=mul(C,H),N=add(mul(H,H),scale(t,-2));
 function primitive(r){let d=0n;for(const v of r)d=gcd(d,v);return d?r.map(x=>x/d):r}
 function kernel(rows,n){
  let k=0,piv=[];
  for(let c=0;c<n;c++){
   const ii=rows.findIndex((r,i)=>i>=k&&r[c]!==0n);if(ii<0)continue;
   [rows[k],rows[ii]]=[rows[ii],rows[k]];let v=rows[k][c];
   for(let j=0;j<rows.length;j++)if(j!==k&&rows[j][c]){const u=rows[j][c];rows[j]=primitive(rows[j].map((x,i)=>v*x-u*rows[k][i]))}
   piv.push(c);k++;
  }
  const free=Array.from({length:n},(_,i)=>i).filter(i=>!piv.includes(i));
  return free.map(col=>{const D=piv.reduce((s,j,i)=>s*rows[i][j],1n),x=Array(n).fill(0n);x[col]=D;for(let i=0;i<piv.length;i++)x[piv[i]]=-rows[i][col]*D/rows[i][piv[i]];const v=primitive(x);return v.find(q=>q)<0n?v.map(t=>-t):v});
 }
 const out=[];
 for(let m=6;m<=9;m++)for(const s0 of [1,-1])for(const s1 of [1,-1])for(const s2 of [1,-1]){
  const ny=m-5,nz=m-3,n=ny+nz,rows=[];
  for(let d=15-m;d<=m+4;d++)rows.push(Array.from({length:n},(_,j)=>j<ny?(M[d-j]??0n):-(N[d-(j-ny)]??0n)));
  for(const [x,e]of [[0,s0],[-1,s1]])rows.push(Array.from({length:n},(_,j)=>j<ny?-BigInt(e)*BigInt(x)**BigInt(j):BigInt(x)**BigInt(j-ny)));
  let re=1n,im=0n;const gx=[];
  for(let j=0;j<nz;j++){const D=1n<<BigInt(nz-1-j);gx.push([re*D,im*D]);[re,im]=[-re-im,re-im]}
  for(let k=0;k<2;k++)rows.push(Array.from({length:n},(_,j)=>j<ny?-BigInt(s2)*gx[j][k]:gx[j-ny][k]));
  const K=kernel(rows,n).map(v=>v.map(String));out.push({m,s0,s1,s2,dim:K.length,K});
 }
 return out;
}
console.log(JSON.stringify(pronicOrbits(),null,2));
