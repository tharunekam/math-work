function midpointPencil(k,pm,tau,side){
const sq=x=>[0,1,3,2][x];function mul(a,b){let r=0;if(b&1)r^=a;if(b&2)r^=[0,2,3,1][a];return r}
function plus(map,e,a){const b=(map.get(e)||0)^a;if(b)map.set(e,b);else map.delete(e)}
function red(ph){let out=new Map();for(let [e,l] of ph){while(e&&e%2===0){e/=2;l=sq(l)}plus(out,e,l)}return out}
const H=2**(k+1),C=pm===1?2:3,B=new Map([[0,tau^C^side]]);plus(B,1,1);plus(B,2,1);for(let i=0;i<=k+1;i++)plus(B,2**i,1);const F=new Map();for(let [e,l] of B){plus(F,8-H+e,l);plus(F,e-H,l)}
let phases=[],A=0,Bw=0,E=0;for(let ep=0;ep<2;ep++)for(let l=0;l<4;l++){let polynomial=new Map(),finite=new Map();plus(polynomial,1,ep);
for(let [e,c] of F){const v=mul(l,c);if(e<0){plus(finite,e,v);continue}
 // v=a+omega^2, conjugate coordinate a+omega.
 for(let j=0;j<=e;j++)if((j&e)===j){let v1=v;for(let i=0;i<e-j;i++)v1=mul(v1,3);plus(polynomial,j,v1^sq(v1))}
}
const rp=red(polynomial),rf=red(finite),constant=rp.get(0)||0;rp.delete(0);if(constant>1||[...rp.values()].some(x=>x!==1))throw Error('descent');
const pole=-Math.min(0,...rf.keys()),inf=Math.max(0,...rp.keys()),num=(pole?2:0)+(inf?1:0);const sign=(ep*tau^(l>=2?1:0)^constant)?-1:1;
if(!num)A+=sign;else {Bw+=2*pole+inf+num-2;E+=inf?0:1}phases.push([ep,l,pole,inf,constant,sign])
}return {k,pm,tau,side,A,B:Bw,E,phases}
}
function midpointDirect(p){
 const Q=2**p,M=Q-1,ex=new Uint32Array(2*M),lg=new Uint32Array(Q);let mod;
 for(mod=Q+1;mod<2*Q;mod+=2){let v=1,k=0;do{lg[v]=k;ex[k]=ex[k+M]=v;k++;v*=2;if(v>=Q)v^=mod}while(v!==1&&k<M);if(k===M&&v===1)break}
 const sm=(a,b)=>a&&b?ex[lg[a]+lg[b]]:0;
 function mul(x,y){let a=x%Q,b=Math.floor(x/Q),c=y%Q,d=Math.floor(y/Q),z=sm(a,c);return (z^sm(b,d))+Q*(sm(a^b,c^d)^z)}
 function inv(x){let a=x%Q,b=Math.floor(x/Q),nor=sm(a,a^b)^sm(b,b);if(!nor)throw Error('zero');let ii=ex[M-lg[nor]];return sm(a^b,ii)+Q*sm(b,ii)}
 const tr=new Uint8Array(Q);for(let a=0;a<Q;a++){let x=a,v=0;for(let i=0;i<p;i++){v^=x;x=sm(x,x)}if(v>1)throw Error('trace');tr[a]=v}
 const cc=Q^(p%4===3?1:0),rows=[];for(let k=-1;k<=4;k++){if(p+k<1)continue;let s=p+k;for(let side=0;side<2;side++){let counts=[0,0];
 for(let a=0;a<Q;a++){
   let w=a+Q,v=w^1,z=mul(w,w);z=mul(z,z);let fs=z,S=0,last=0;
   for(let i=0;i<s;i++){S^=fs;last=fs;fs=mul(fs,fs)}
   const direct=mul(mul(z,z),mul(inv(last),S^side));
   let va=v,B=tr[a]^cc^w^mul(w,w)^side;for(let i=0;i<=k+1;i++){B^=va;if(i<k+1)va=mul(va,va)}
   let w8=mul(z,z),candidate=mul(w8,mul(inv(va),B));if(candidate!==direct)throw Error('midpoint identity');
   if(tr[direct%Q]===1&&tr[Math.floor(direct/Q)]===0)counts[tr[a]]++;
 }
 const bounds=counts.map((v,i)=>{let h=midpointPencil(k,p%4,i,side);if(8*v+1e-8<h.A*Q-h.B*Math.sqrt(Q)-h.E)throw Error('Weil bound');return [h.A,h.B,h.E]});
 rows.push({k,s,side,counts,bounds})}}
 return {p,mod,rows}
}
function signedTraceFinite(p){
 const m=2*p,q=2**m,k=2**p;let mod;const ex=new Uint32Array(2*(k-1)),lg=new Uint32Array(k);
 for(mod=k+1;mod<2*k;mod+=2){let v=1,i=0;do{lg[v]=i;ex[i]=ex[i+k-1]=v;i++;v*=2;if(v>=k)v^=mod}while(v!==1&&i<k-1);if(v===1&&i===k-1)break}
 const sm=(x,y)=>x&&y?ex[lg[x]+lg[y]]:0;
 function mu(x,y){let a=x%k,b=Math.floor(x/k),c=y%k,e=Math.floor(y/k),ac=sm(a,c),v=sm(b,e);return (ac^v)+k*(sm(a^b,c^e)^ac)}
 function po(x,n){let a=1;while(n){if(n%2)a=mu(a,x);x=mu(x,x);n=Math.floor(n/2)}return a}
 function rel(x){let y=0;for(let i=0;i<p;i++){y^=x;x=mu(x,x);x=mu(x,x)}return y}
 const gcd=(a,b)=>b?gcd(b,a%b):a,forms=[];
 for(let s=1;s<m;s++)for(let side=0;side<2;side++){const r=2**s+(side?1:-1);if(gcd(r,q+1)!==1)continue;const d=(5+(q-1)*((((r-5)*(q/2))%(q+1)+q+1)%(q+1)))%(q*q-1);let known='';if([1,q].includes(r%(q+1)))known='dyadic';else if([9,q+1-9].includes(r%(q+1)))known='mixed-nine';
 let row={s,side,r,d,known};if(!known){for(let a=0;a<k;a++){let z=mu(k+a,k+a);z=mu(z,z);let S=0,v=z;for(let i=0;i<s;i++){S^=v;v=mu(v,v)}let h=((5-r)*(q/2))%(q-1);if(h<0)h+=q-1;let H=side?(S^1):mu(S,po(z,q-2));let y=mu(po(z,h),H);if(rel(y)===1){row.z=z;row.y=y;row.a=a;break}}
 if(row.z===undefined){
    for(let z=1;z<q;z++){const t=rel(z);if((t^mu(t,t))!==1)continue;
      let S=0,v=z;for(let i=0;i<s;i++){S^=v;v=mu(v,v)}let h=((5-r)*(q/2))%(q-1);if(h<0)h+=q-1;
      let H=side?(S^1):mu(S,po(z,q-2)),y=mu(po(z,h),H);if(rel(y)===1){row.z=z;row.y=y;row.fallback=true;break}
    }
  }
  if(row.z===undefined)throw Error('missing trace point');
  function solve(map,target){const basis=[],pre=[];function red(v,a){while(v){let i=31-Math.clz32(v);if(!basis[i])break;v^=basis[i];a^=pre[i]}return [v,a]}
    for(let i=0;i<m;i++){let w=2**i,[v,a]=red(map(w),w);if(v){let j=31-Math.clz32(v);basis[j]=v;pre[j]=a}}let [bad,o]=red(target,0);if(bad)throw Error('linear lift');return o}
  const v=solve(x=>po(x,4)^x,row.y^1),t=solve(x=>mu(x,x)^x,row.z^k);
  function lm(x,y){let a=x%q,b=Math.floor(x/q),c=y%q,e=Math.floor(y/q),ac=mu(a,c),bb=mu(b,e);return (ac^mu(k,bb))+q*(mu(a^b,c^e)^ac)}
  function lp(x,n){let u=1;while(n){if(n%2)u=lm(u,x);x=lm(x,x);n=Math.floor(n/2)}return u}
  const add=(x,y)=>((x%q)^(y%q))+q*(Math.floor(x/q)^Math.floor(y/q));
  row.inputs=[v,v^1,v^k,v^k^1,q+t,q+(t^1)];
  if(new Set(row.inputs).size!==6||row.inputs.some(x=>add(lp(x,d),lp(add(x,1),d))!==row.y))throw Error('original derivative')
 }forms.push(row)}
 return {p,m,mod,eta:k,rows:forms}
}
const pencils=[-1,0,1,2,3,4].flatMap(k=>[1,3].flatMap(pm=>[0,1].flatMap(side=>[0,1].map(t=>midpointPencil(k,pm,t,side)))));const direct=[3,5,7,9,11,13,15].map(midpointDirect);const finite=[3,5,7,9,11].map(signedTraceFinite);console.log(JSON.stringify({bounds:[-1,0,1,2,3,4].map(k=>{let x=pencils.filter(a=>a.k===k);return [k,Math.min(...x.map(a=>a.A)),Math.max(...x.map(a=>a.B)),Math.max(...x.map(a=>a.E))]}),physical_values:6*finite.reduce((n,p)=>n+p.rows.filter(r=>r.inputs).length,0),direct},null,2));
