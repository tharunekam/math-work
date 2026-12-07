function genericFirst(pattern,phase1,phase2,prime=60601){
 const p=prime,B=30;
 if(p>1000000 || (p-1)%B!==0 || p<=2)throw Error('require small split prime');
 for(let u=2;u*u<=p;u++)if(p%u===0)throw Error('prime check');
 const mod=(v,m)=>(v%m+m)%m;
 function power(a,n){let z=1;while(n){if(n%2)z=z*a%p;a=a*a%p;n=Math.floor(n/2);}return z;}
 let root;for(let a=2;!root;a++){const z=power(a,(p-1)/B);if([2,3,5].every(k=>power(z,B/k)!==1))root=z;}
 const low=Array.from({length:B},(_,i)=>power(root,i)), exp=[0,pattern[0],pattern[0]+pattern[1]],is=exp.map(x=>12*x),hs=[0,phase1,phase2];
 function mon(i,h){return new Map([[i,[low[mod(h,B)],low[mod(-h,B)]]]]);}
 function put(M,i,a,b){const o=M.get(i)||[0,0],x=mod(o[0]+a,p),y=mod(o[1]+b,p);if(x||y)M.set(i,[x,y]);else M.delete(i);}
 function add(A,B,k=1){const z=new Map(A);for(const [i,[a,b]] of B)put(z,i,k*a,k*b);return z;}
 function conj(A){return new Map([...A].map(([i,[a,b]])=>[-i,[b,a]]));}
 function mul(A,B){const z=new Map();for(const [i,[a,b]] of A)for(const [j,[u,v]] of B)put(z,i+j,a*u,b*v);return z;}
 function recRaw(A){const a=[...A].filter(([,c])=>c[0]),b=[...conj(A)].filter(([,c])=>c[0]);if(!a.length||!b.length)return true;if(a.length!==b.length)return false;
  a.sort((u,v)=>u[0]-v[0]);b.sort((u,v)=>u[0]-v[0]);const shift=a[0][0]-b[0][0],C=a[0][1][0],D=b[0][1][0];return a.every(([i,[v]],j)=>i-b[j][0]===shift&&(D*v-C*b[j][1][0])%p===0);}
 function aliased(A){const sums=new Map(),keys=[...A.keys()];for(let i=0;i<keys.length;i++)for(let j=i;j<keys.length;j++){const t=keys[i]+keys[j],r=mod(t,125),old=sums.get(r);if(old!==undefined&&old!==t)return true;sums.set(r,t);}return false;}
 function rec(A){if(recRaw(A))return true;if(!aliased(A))return false;
    for(let b=1;b<=4;b++){
      function fold(P,shift){const M=new Map();for(const [e,[v,w]] of P){const f=e+shift,i=mod(f,125),c=(f-i)/125;
       put(M,i,v*low[mod(6*b*c,30)],w*low[mod(-6*b*c,30)]);}return M;}
      const lhs=fold(A,0),B=conj(A),rhs=fold(B,0),L=[...lhs].filter(([,x])=>x[0]),H=[...rhs].filter(([,x])=>x[0]);
      if(!L.length||!H.length)return true;if(L.length!==H.length)continue;
      const [e,[v]]=L[0];
      for(const [t] of H){const Z=fold(B,e-t),u=Z.get(e)?.[0];if(!u)continue;
       if(L.every(([k,[w]])=>{const q=Z.get(k)?.[0];return q&&(w*u-v*q)%p===0;}))return true;
      }
    }return false;
 }
 function offsets(r,a,c){
  const P=[[r,0],[a,0],[0,1]],Q=[[r,0],[c,0],[0,1]],mul=P.flatMap(([i,j])=>Q.map(([k,l])=>[i-k,j-l]));
  const vals=new Set();for(const support of [P,Q,mul]){const pairs=support.flatMap(([i,j])=>support.map(([k,l])=>[i+k,j+l]));for(const [i,j] of pairs)for(const [k,l] of pairs)if(l!==j){const e=12*(k-i)/(j-l);if(!Number.isInteger(e))throw Error('exponent denominator');vals.add(e);}}return [...vals].sort((a,b)=>a-b);
 }
 // y=30 arg(X)/(2 pi), one period 0..30; use rational interval endpoints.
 const cmp=(a,b)=>a[0]*b[1]-b[0]*a[1],mn=(a,b)=>cmp(a,b)<0?a:b,mx=(a,b)=>cmp(a,b)>0?a:b;
 function nonempty(a,b){if(cmp(a,b)>0)return false;const n=-Math.floor(-625*a[0]/(30*a[1])),m=Math.floor(625*b[0]/(30*b[1]));return n<=m&&(n%5!==0||n<m);}
 function near(ranges,e,h){if(e<0)return near(ranges,-e,-h);h=mod(h,30);if(!e)return Math.min(h,30-h)<=5?ranges:[];
  const out=[];for(const [l,u] of ranges){
   const first=Math.ceil(((e*l[0]+(h-5)*l[1])/(30*l[1]))-1),last=Math.floor(((e*u[0]+(h+5)*u[1])/(30*u[1]))+1);
   for(let i=first;i<=last;i++){const a=mx(l,[30*i-h-5,e]),b=mn(u,[30*i-h+5,e]);if(nonempty(a,b))out.push([a,b]);}
  }
  return out;
 }
 const U=is.map((e,i)=>mon(e,hs[i]));let domain=[[[0,1],[30,1]]];for(let i=0;i<3;i++)for(let j=0;j<i;j++)domain=near(domain,is[i]-is[j],hs[i]-hs[j]);
 const goods=[];
 for(let j=0;j<3;j++){const others=[0,1,2].filter(i=>i!==j),[a,c]=others,arr=[];
  for(const k of offsets(exp[j],exp[a],exp[c]))for(let h=0;h<30;h++){
   if(k===is[j]&&mod(h-hs[j],30)===15)continue;
   let allowed=near(domain,k-is[j],h-hs[j]+15);if(!allowed.length)continue;
   const Y=add(U[j],mon(k,h)),P=add(Y,U[a],-1),Q=add(Y,U[c],-1),H1=rec(P),H2=rec(Q);
   if(!H1&&!H2&&!rec(mul(P,conj(Q))))continue;
   const off=[];if(!H1)off.push(P);if(!H2)off.push(Q);
   const delta=mod(h-hs[j],30);let apex=null;
   if(k===is[j]&&(delta===10||delta===20)){apex=[is[j],mod(hs[j]+(delta===10?5:-5),30)];for(let l=0;l<3;l++)allowed=near(allowed,apex[0]-is[l],apex[1]-hs[l]);}
   if(allowed.length)arr.push({k,h,Y,off,apex,allowed});
  }
  goods.push(arr);
 }
 function intersect(L,R){const a=[];let i=0,j=0;while(i<L.length&&j<R.length){const lo=mx(L[i][0],R[j][0]),hi=mn(L[i][1],R[j][1]);if(nonempty(lo,hi))a.push([lo,hi]);if(cmp(L[i][1],R[j][1])<0)i++;else j++;}return a;}
 const hits=[];for(const a of goods[0])for(const b of goods[1])for(const c of goods[2]){
  const active=[a,b,c],choices=intersect(intersect(a.allowed,b.allowed),c.allowed);if(!choices.length)continue;
  let bank=active.flatMap(a=>a.off);for(let i=0;i<3;i++)for(let j=0;j<i;j++){const w=add(active[i].Y,active[j].Y,-1);if(!rec(w))bank.push(w);}
  if(bank.length){const t=conj(bank[0]);if(!bank.every(w=>rec(mul(w,t))))continue;}
  hits.push(active.map(v=>[v.k,v.h]));
 }
 return {pattern,phase1,phase2,initialIntervals:domain.length,choices:goods.map(a=>a.length),hits};
}
const patterns=[[1,1],[1,2],[1,3],[1,4],[1,5],[1,6],[1,7],[1,8],[2,3],[2,5],[2,7],[3,4],[3,5],[3,7],[3,8],[4,5],[4,7]];
const out=[];for(const [i,j] of patterns){const seen=new Set();for(let h=0;h<30;h++)for(let l=0;l<30;l++){if(h%6===0||l%6===0||h%6===l%6)continue;const orbit=[];for(const eps of [-1,1])for(let g=0;g<5;g++)orbit.push([(eps*h+6*g*i+300)%30,(eps*l+6*g*(i+j)+300)%30].join('/'));const key=orbit.sort()[0];if(seen.has(key))continue;seen.add(key);out.push(genericFirst([i,j],h,l,Number(process.argv[2]||60601)));}if(seen.size!==50)throw Error('missing low phase orbit');}
console.log(JSON.stringify(out));
