'use strict';
const factorial=[1n];
function fac(k){while(factorial.length<=k)factorial.push(factorial.at(-1)*BigInt(factorial.length));return factorial[k];}
function bin(n,k){return fac(n)/(fac(k)*fac(n-k));}
function floorDiv(a,b){const t=a/b;return a%b<0n?t-1n:t;}
function ceilDiv(a,b){return -floorDiv(-a,b);}
function sqrtCeil(a){if(a<0n)throw Error('negative radicand');if(!a)return 0n;let x=1n<<BigInt(Math.ceil(a.toString(2).length/2));for(;;){const y=(x+a/x)/2n;if(y>=x)return x*x===a?x:x+1n;x=y;}}
function rationalMajorant(sample){
 const n=sample.f.length,N=BigInt(n),W=10n**14n,Q=10n**12n,c=sample.scale.map(BigInt);
 const nu=BigInt(Math.max(0,...sample.axes.axes.flatMap(a=>a.brackets.map(b=>-b[0]))));
 if(sample.z.centeredMatrixOperatorError!=='2e-11')throw Error('precision mismatch');
 const rows=c.map((x,i)=>c.map((y,j)=>floorDiv(-x*y*BigInt(sample.f[Math.abs(i-j)])*W,N*N*Q*Q)));
 const sums=rows.map(row=>row.reduce((a,b)=>a+b,0n)),total=sums.reduce((a,b)=>a+b);
 const shift=N+(2n*nu+20n)*(W/Q);
 const A=rows.map((row,i)=>row.map((b,j)=>N*N*b-N*sums[i]-N*sums[j]+total+(i===j?N*N-N:-N)*shift));
 if(A.some(r=>r.reduce((a,b)=>a+b,0n)!==0n))throw Error('not centered');
 return {A,J:N*N*W};
}
function markedMoments(A,limit){
 const n=A.length,M=Math.floor(limit/2);
 const pow=[null,A];
 for(let r=2;r<=Math.max(limit,2*M);r++){const prev=pow[r-1],out=A.map(()=>Array(n).fill(0n));for(let i=0;i<n;i++)for(let j=0;j<=i;j++){let v=0n;for(let k=0;k<n;k++)v+=prev[i][k]*A[j][k];out[i][j]=v;out[j][i]=v;}pow.push(out);}
 const h=i=>(2n**BigInt(i))*fac(i),trace=j=>pow[j].reduce((s,r,i)=>s+r[i],0n),B=[1n];
 for(let i=1;i<=M;i++){let v=0n;for(let j=1;j<=i;j++)v+=(2n**BigInt(j-1))*fac(i-1)/fac(i-j)*trace(2*j)*B[i-j];B.push(v);}
 function conv(a,b,p){const v=Array(p+1).fill(0n);for(let t=0;t<=p;t++)for(let j=0;j<=t;j++)v[t]+=(a[j]||0n)*(b[t-j]||0n);return v;}
 function powers(a,max,p){const r=[[1n]];for(let j=1;j<=max;j++)r.push(conv(r[j-1],a,p));return r;}
 const raw=[0n,0n],mom={},pair=B.map((v,m)=>v*h(m));
 for(let ell=2;ell<=limit;ell++)raw.push(A.reduce((s,r)=>s+r.reduce((w,a)=>w+a**BigInt(ell),0n),0n));
 for(let ell=3;ell<=limit;ell++){
  const p=Math.floor((limit-ell)/2),H=Math.min(Math.floor(ell/2),p),w=Array(p+1).fill(0n);
  const diag=Array.from({length:n},(_,i)=>powers(Array.from({length:p+1},(_,j)=>pow[2*j+2][i][i]),H,p));
  const factors=Array.from({length:H+1},(_,i)=>fac(ell)**2n/(fac(ell-2*i)*h(i)**2n));
  for(let i=0;i<n;i++)for(let j=0;j<=i;j++){
   const cross=powers(Array.from({length:p+1},(_,r)=>pow[2*r+1][i][j]),ell,p);
   for(let a=0;a<=H;a++){const v=conv(conv(diag[i][a],diag[j][a],p-a),cross[ell-2*a],p-a),f=factors[a]*(i===j?1n:2n);for(let t=a;t<=p;t++)w[t]+=v[t-a]*f;}
  }
  mom[ell]=w.map((_v,t)=>{let s=0n;for(let j=0;j<=t;j++)s+=B[j]*w[t-j]*(h(t)/h(j));return h(t)*s;});
 }
 return {raw,pair,mom};
}
function degreeBounds(A,J,limit){
 const n=A.length,W=10n**32n,scale=10n**12n,{raw,pair,mom}=markedMoments(A,limit);
 const sq=(v,den)=>sqrtCeil(ceilDiv(v*W*W,den));
 const rawN=raw.map((v,k)=>sq(v,J**BigInt(k)));
 const bare=pair.map((v,t)=>sq(v,fac(2*t)*J**BigInt(2*t))),joint={};
 for(const [ell,vals]of Object.entries(mom))joint[ell]=vals.map((v,t)=>{const k=Number(ell)+2*t;return sq(v,fac(k)*J**BigInt(k));});
 const result=[];
 for(let k=1;k<=limit;k++){let sum=0n;
  function walk(left,min,parts){if(left){for(let d=min;d<=left;d++){parts.push(d);walk(left-d,d,parts);parts.pop();}return;}
   const cnt=new Map();for(const d of parts)cnt.set(d,(cnt.get(d)||0)+1);const t=cnt.get(2)||0,others=parts.filter(d=>d!==2);
   let weight=1n;for(const [d,m]of cnt)weight*=BigInt(d)**BigInt(m)*fac(m);
   function term(start,omit){let x=start;for(let i=0;i<others.length;i++)if(i!==omit)x=ceilDiv(x*rawN[others[i]],W);return x;}
   let best=term(bare[t],-1);for(let i=0;i<others.length;i++){const x=term(joint[others[i]][t],i);if(x<best)best=x;}
   sum+=ceilDiv(best,weight);}
  walk(k,2,[]);result.push(ceilDiv(BigInt(n)**BigInt(k)*sum*sum*scale,bin(n,k)*W*W).toString());}
 return result;
}
module.exports={rationalMajorant,markedMoments,degreeBounds};