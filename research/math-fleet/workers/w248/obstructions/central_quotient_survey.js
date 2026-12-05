function primeMarkedGroup(p,q){
  const inv=new Uint16Array(p);for(let i=1;i<p;i++){for(let j=1;j<p;j++)if(i*j%p===1){inv[i]=j;break;}}
  const m=q?(p-1)/2:p-1,F=m*p,V=m*(p+p*p), mod=x=>x<0?x+p:x>=p?x-p:x,neg=x=>x===0?0:p-x;
  function rank(a,b,c,d){if(q&&(a||b)>m){a=neg(a);b=neg(b);c=neg(c);d=neg(d);}return a===0?(b-1)*p+d:F+((a-1)*p+b)*p+c;}
  const gp=new Uint32Array(V),gq=new Uint32Array(V),tp=new Uint32Array(V),tm=new Uint32Array(V);
  for(let i=0;i<V;i++){let a,b,c,d;if(i<F){a=0;b=Math.floor(i/p)+1;c=neg(inv[b]);d=i%p;}else{const j=i-F;a=Math.floor(j/(p*p))+1;b=Math.floor(j/p)%p;c=j%p;d=((1+b*c)*inv[a])%p;}
    gp[i]=rank(b,neg(a),d,neg(c));gq[i]=rank(neg(b),a,neg(d),c);tp[i]=rank(a,mod(b+a),c,mod(d+c));tm[i]=rank(a,mod(b-a),c,mod(d-c));}
  return [gp,gq,tp,tm,rank(1,0,0,1)];
}
function productMarked(A,B,wantAll=false){const m=A[0].length,n=B[0].length,N=m*n,root=A[4]*n+B[4];if(!wantAll&&N>9000000)return null;
 const U=new Uint8Array(N),Q=new Uint32Array(N);let tail=1,head=0;Q[0]=root;U[root]=1;const h=[];
 while(head<tail){let stop=tail;h.push(tail-head);while(head<stop){let z=Q[head++],a=Math.floor(z/n),b=z-a*n;for(let j=0;j<4;j++){const t=A[j][a]*n+B[j][b];if(!U[t]){U[t]=1;Q[tail++]=t;}}}}
 if(tail!==N)throw Error("product non-generation "+tail+"/"+N);return h;
}
function coordinateProduct(A,B){const m=A[0].length,n=B[0].length,N=m*n;let P=Array.from({length:4},()=>new Uint32Array(N));for(let a=0;a<m;a++)for(let b=0;b<n;b++)for(let j=0;j<4;j++)P[j][a*n+b]=A[j][a]*n+B[j][b];P.push(A[4]*n+B[4]);return P;}
function dip(h){let d=-1;for(let k=0;k<h.length-1;k++){if(h[k]>h[k+1]&&d<0)d=k;if(h[k]<h[k+1]&&d>=0)return[d,k];}return null;}
const primes=[3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61],out=[],g2=primeMarkedGroup(2,false);
for(const p of primes) for(const q of primes.filter(v=>v>p)) for(const even of [true,false]) for(const [qp,qq] of [[true,false],[false,true],[true,true]]){
  if((p**3-p)*(q**3-q)*(even?6:1)/(qp?2:1)/(qq?2:1)>9000000) continue;
  let a=primeMarkedGroup(p,qp),b=primeMarkedGroup(q,qq);
  if(even)a=coordinateProduct(g2,a);
  const h=productMarked(a,b);
  out.push({p,q,ev:even,qp,qq,N:a[0].length*b[0].length,h,v:dip(h)});
}
console.log(JSON.stringify(out));
