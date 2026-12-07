function gcdNumber(a,b) { while (b) [a,b]=[b,a%b]; return a; }
function gcdBig(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a;}
function rootFloor(n,k){
  if(n<0n)throw Error("negative radicand");if(n<2n)return n;
  let x=1n<<BigInt(Math.ceil(n.toString(2).length/k)),K=BigInt(k);
  while(true){let y=((K-1n)*x+n/x**(K-1n))/K;if(y>=x)return x;x=y;}
}
function primeList(max){
 const flags=new Uint8Array(max+1),pr=[];for(let n=2;n<=max;n++)if(!flags[n]){pr.push(n);for(let k=n*n;k<=max;k+=n)flags[k]=1;}return pr;}


function residueSearch(h,p){
 const mod=v=>(v%p+p)%p;
 function inv(a,m){let b=m,x=1,y=0;while(b){let q=Math.floor(a/b);[a,b]=[b,a-q*b];[x,y]=[y,x-q*y];}if(a!==1)throw Error("inverse");return (x%m+m)%m;}
 function combine(a,m,b,n){const g=gcdNumber(m,n),q=n/g;if((b-a)%g)return null;if(q===1)return a;const t=(((b-a)/g%q+q)%q)*inv(m/g%q,q)%q;return t*m+a;}
 const R=16889935468;if(p<=3||p%3!==1||R%p===0||h%p===0)return null;
 const re=R%p,roots=[];for(let t=1;t<p;t++)if((t*t%p)*t%p===re)roots.push(t);
 if(roots.length!==3||roots.includes(h%p))return null;
 const points=[],orders=[],lookup=[];
 for(const a of roots){const d=mod(a-h),x=mod(a*d),y=mod(x*d),Q=[x,y],bm=mod(y*y-mod(x*x)*x);if(!bm||!x||!y)return null;
  function add(P,T){if(!P)return T;if(!T)return P;const [u,v]=P,[w,z]=T;
   if(u===w&&mod(v+z)===0)return null;
   let m=u===w?mod(3*u*u*inv(mod(2*v),p)):mod((z-v)*inv(mod(w-u),p));let X=mod(m*m-u-w);return [X,mod(m*(u-X)-v)];
  }
  let t=Q,n=1,map=new Map([[-1,[0]]]);while(t){const key=mod(t[0]*inv(x,p));if(!map.has(key))map.set(key,[]);map.get(key).push(n);t=add(t,Q);n++;if(n>p+2*Math.ceil(Math.sqrt(p))+1)throw Error("Hasse");}
  points.push(Q);lookup.push(map);orders.push(n);
 }
 const [u,v,w]=orders,uv=u*(v/gcdNumber(u,v)),L=uv*(w/gcdNumber(uv,w)),res=[];
 for(const [value,xs] of lookup[0]){const ys=lookup[1].get(value),zs=lookup[2].get(value);if(!ys||!zs)continue;
  for(const x of xs)for(const y of ys){const xy=combine(x,u,y,v);if(xy===null)continue;for(const z of zs){let r=combine(xy,uv,z,w);if(r!==null)res.push(r);}}
 }
 res.sort((a,b)=>a-b);if(res[0]!==0||!res.includes(1)||!res.includes(L-1))throw Error("missing marked points");
 return {h,p,roots,points,orders,L,res};
}

function localDerivatives(c){
 const {h,p,L,roots,orders}=c,P=BigInt(p),M=P*P,R=16889935468n,H=BigInt(h),mod=(x,m)=>(x%m+m)%m;
 function inv(a,m){a=mod(a,m);let b=m,x=1n,y=0n;while(b){const q=a/b;[a,b]=[b,a-q*b];[x,y]=[y,x-q*y];}if(a!==1n)throw Error("nonunit");return mod(x,m);}
 const rows=[];
 for(let i=0;i<3;i++){
  const t=BigInt(roots[i]),o=orders[i];if(o<3)throw Error("marked point small order");
  const a=t+P*mod((R-t**3n)/P*inv(3n*t*t,P),P);if(mod(a**3n-R,M))throw Error("Hensel");
  const x=mod(a*(a-H),M),y=mod(x*(a-H),M);
  let u=x,v=y;
  for(let n=1;n<o-1;n++){const slope=n===1?mod(3n*u*u*inv(2n*v,M),M):mod((v-y)*inv(u-x,M),M);
   const z=mod(slope*slope-u-x,M);v=mod(slope*(u-z)-v,M);u=z;
  }
  if(mod(u-x,P)||mod(v+y,P))throw Error("incorrect negative point");
  const t0=mod((u-x)*inv(v-y,M),M);if(t0%P)throw Error("expected a first-order pole parameter");
  const tau=mod(BigInt(L/o)*(t0/P),P),tangent=mod(2n*y*tau*inv(x,P),P),pole=mod(x*tau*tau,P);
  rows.push({root_mod_p2:Number(a),order:o,negative_multiple:[Number(u),Number(v)],parameter_mod_p2:Number(t0),tau:Number(tau),tangent:Number(tangent),pole:Number(pole)});
 }return {...c,rows};
}

const probes=[[57,1117],[868,613],[57,277],[868,541]];
const receipt=probes.map(([h,p])=>{
 const c=localDerivatives(residueSearch(h,p));
 if(c.res.join(",")!==[0,1,c.L-1].join(","))throw Error("extra mod-p disk");
 if(new Set(c.rows.map(r=>r.tangent)).size<2||new Set(c.rows.map(r=>r.pole)).size<2)throw Error("inconclusive leading term");
 return c;
});
console.log(JSON.stringify(receipt,null,2));