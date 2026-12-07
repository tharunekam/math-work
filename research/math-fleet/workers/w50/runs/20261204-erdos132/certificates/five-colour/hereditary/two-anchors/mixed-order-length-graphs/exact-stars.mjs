export function signedRadius(n,F) {
 const d=(F.length-1)/2;
 const add=(a,b)=>Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n));
 const mul=(a,c)=>a.map(x=>x*c),trim=a=>{while(a.length&&a.at(-1)===0n)a.pop();return a;};
 const tr=[[2n],[0n,1n]];
 for(let k=2;k<F.length;k++)tr.push(trim(add([0n,...tr[k-1]],mul(tr[k-2],-1n))));
 let Psi=[BigInt(F[d])];for(let k=1;k<=d;k++)Psi=add(Psi,mul(tr[k],BigInt(F[d+k])));
 if(Psi.at(-1)!==1n)throw Error("real polynomial must be monic");
 function reduce(t){let a=trim(t.slice());while(a.length>Psi.length-1){const c=a.at(-1),j=a.length-Psi.length;for(let i=0;i<Psi.length;i++)a[j+i]-=c*Psi[i];trim(a);}return a;}
 const D=10n**48n;
 const evalAt=(a,x)=>a.reduce((s,c,i)=>s+c*x**BigInt(i)*D**BigInt(a.length-1-i),0n);
 let lo=2n*D-(40n*D+BigInt(n*n)-1n)/BigInt(n*n),hi=2n*D;
 if(!(evalAt(Psi,lo)<0n&&evalAt(Psi,hi)>0n))throw Error("largest-real-root isolation failed");
 while(hi-lo>1n){const mid=(lo+hi)/2n;if(evalAt(Psi,mid)<=0n)lo=mid;else hi=mid;}
 const trace=tr.map(reduce);
 function sign(sq){
  let a=[-2n];for(let k=0;k<sq.length;k++)if(sq[k])a=add(a,mul(trace[k],BigInt(sq[k])));trim(a);
  if(!a.length)return 0;
  let low=0n,high=0n;
  for(let j=0;j<a.length;j++){const c=a[j],v=D**BigInt(a.length-1-j);low+=c*(c<0n?hi:lo)**BigInt(j)*v;high+=c*(c<0n?lo:hi)**BigInt(j)*v;}
  if(low>0n)return 1;if(high<0n)return -1;throw Error("refine real root interval");
 }
 return {sign,interval:[String(lo),String(hi),String(D)],polynomial:Psi.map(String)};
}
export function phaseGraph(n) {
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 const phi=new Map;
 for(let k=1;k<=n;k++)if(n%k===0){let t=Array(k+1).fill(0);t[k]=1;t[0]=-1;for(let [j,q]of phi)if(k%j===0){let ans=Array(t.length-q.length+1).fill(0);for(let i=ans.length-1;i>=0;i--){ans[i]=t[i+q.length-1];for(let z=0;z<q.length;z++)t[i+z]-=ans[i]*q[z];}if(t.some(Boolean))throw Error("bad cyclotomic recurrence");t=ans;}phi.set(k,t);}
 const safe=v=>{if(!Number.isSafeInteger(v))throw Error("integer precision");return v;};
 const F=phi.get(n),arch=signedRadius(n,F),d=F.length-1,z=Array(d).fill(0),one=z.slice();one[0]=1;
 const plus=(a,b)=>a.map((x,i)=>safe(x+b[i])),minus=(a,b)=>a.map((x,i)=>safe(x-b[i])),key=x=>x.join(',');
 function mult(a,b){const c=Array(2*d-1).fill(0);for(let i=0;i<d;i++)if(a[i])for(let j=0;j<d;j++)c[i+j]=safe(c[i+j]+safe(a[i]*b[j]));for(let i=c.length-1;i>=d;i--)if(c[i])for(let j=0;j<d;j++)c[i-d+j]=safe(c[i-d+j]-safe(F[j]*c[i]));const v=c.slice(0,d);if(v.some(x=>!Number.isSafeInteger(x)))throw Error("integer precision");return v;}
 const root=z.slice();root[1]=1;const w=[one];for(let i=1;i<n;i++)w.push(mult(w.at(-1),root));
 const units=Array.from({length:n},(_,i)=>i).filter(k=>gcd(k,n)===1),conj=(v,k=n-1)=>v.reduce((s,j,i)=>j?plus(s,w[i*k%n].map(x=>x*j)):s,z),roots=new Set(w.map(key)),C=new Map,I=new Map;
 function invariant(a){const k=key(a);if(I.has(k))return I.get(k);const q=conj(a),r=w.some(t=>key(mult(q,t))===k);I.set(k,r);return r;}
 function get(a){
  const k=key(a);if(C.has(k))return C.get(k);
  let norm=units.reduce((v,r)=>mult(v,conj(a,r)),one);if(norm.slice(1).some(Boolean))throw Error("nonrational norm");
  const sq=mult(a,conj(a)),o={norm:norm[0],long:arch.sign(sq)>0,ray:roots.has(k)};C.set(k,o);return o;
 }
 function valid(S){let first;for(let i=0;i<S.length;i++)for(let j=0;j<i;j++){const v=minus(S[i],S[j]),q=get(v);if(!q.norm||q.norm===1&&q.long)return false;if(q.norm>1){if(invariant(v)||(first&&!invariant(mult(first,conj(v)))))return false;first=v;}}return true;}
 const edges=S=>S.map(v=>S.flatMap((x,i)=>get(minus(v,x)).ray?[i]:[]));
 return {n,d,z,w,plus,minus,key,valid,edges,get,invariant,mult,conj,arch};
}
export function audit(n){
 const G=phaseGraph(n),bound=Math.floor(n/6),fans=[],seen=new Set;
 if(bound>15)throw Error("need alternate narrow-fan enumeration");
 for(let s=1;s<2**bound;s++){
  let f=[0,...Array.from({length:bound},(_,i)=>i+1).filter(j=>s>>(j-1)&1)];
  if(f.length<3)continue;const mirror=f.slice().reverse().map(x=>f.at(-1)-x).join(',');if(seen.has(mirror))continue;seen.add(f.join(','));
  const S=[G.z,...f.map(k=>G.w[k])];if(!G.valid(S))continue;
  const E=G.edges(S),raw=[...new Map(S.slice(1).flatMap((v,i)=>G.w.map((w,j)=>[G.key(G.plus(v,w)),G.plus(v,w)]))).values()].filter(x=>!S.some(y=>G.key(x)===G.key(y))&&G.valid([...S,x]));
  const inner=E.slice(1).map(a=>a.length>1),masks=raw.map(x=>S.slice(1).map(v=>G.get(G.minus(v,x)).ray)),all=Array.from({length:raw.length},(_,i)=>i);let most=inner.filter(Boolean).length;
  function visit(rx,t,picked=[]){most=Math.max(most,t.filter(Boolean).length);if(most===f.length)return;for(let j=0;j<rx.length;j++){const i=rx[j];if(!masks[i].some((v,k)=>v&&!t[k]))continue;const T=[...S,...picked,raw[i]];if(G.valid(T))visit(rx.slice(j+1),t.map((v,k)=>v||masks[i][k]),[...picked,raw[i]]);}}
  visit(all,inner);fans.push({fan:f,leaves:f.length-most,steps:raw.length,innerLinks:inner.filter(Boolean).length});
 }
 return fans;
}