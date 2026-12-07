'use strict';
// Deterministic concrete affine-orbit presentations for arbitrary-order moment curves.
function field(p,n) {
  const q=p**n, mod=x=>((x%p)+p)%p;
  const digits=Array.from({length:q},(_,x)=>Array.from({length:n},(_,j)=>Math.floor(x/p**j)%p));
  const pack=v=>v.reduce((s,a,i)=>s+mod(a)*p**i,0);
  let poly=Array(n).fill(0);
  if(n>1){
    let found=false;
    for(let f=1;f<q&&!found;f++){
      poly=digits[f];
      // For degree two and three a polynomial is irreducible iff it has no base-field root.
      found=Array.from({length:p},(_,x)=>x).every(x=>mod(x**n+poly.reduce((s,a,i)=>s+a*x**i,0))!==0);
      if(found&&n===4){for(let a=0;a<p&&found;a++)for(let b=0;b<p&&found;b++){let v=[...poly,1];for(let i=4;i>=2;i--){v[i-1]-=a*v[i];v[i-2]-=b*v[i]}if(mod(v[0])===0&&mod(v[1])===0)found=false;}}
    }
    if(!found||n>4)throw Error('unimplemented extension');
  }
  const add=Array.from({length:q},()=>Array(q)),mul=Array.from({length:q},()=>Array(q));
  for(let x=0;x<q;x++)for(let y=0;y<q;y++){
    add[x][y]=pack(digits[x].map((v,i)=>v+digits[y][i]));
    const z=Array(2*n-1).fill(0);
    for(let i=0;i<n;i++)for(let j=0;j<n;j++)z[i+j]+=digits[x][i]*digits[y][j];
    for(let d=2*n-2;d>=n;d--)for(let i=0;i<n;i++)z[d-n+i]-=z[d]*poly[i];
    mul[x][y]=pack(z.slice(0,n));
  }
  const pow=(x,d)=>{let a=1;while(d){if(d%2)a=mul[a][x];x=mul[x][x];d=Math.floor(d/2);}return a;};
  const neg=x=>mul[p-1][x];
  return {p,n,q,poly,add,mul,pow,neg};
}
function rank(F,templates,ell,target) {
  const {q,add,mul}=F,piv=Array(q),inv=Array(ell).fill(0);inv[1]=1;
  for(let i=2;i<ell;i++)inv[i]=(ell-Math.floor(ell/i)*inv[ell%i]%ell)%ell;
  let dim=0;
  for(const [pos,neg] of templates)for(let a=1;a<q;a++)for(let b=0;b<q;b++){
    const r=new Int16Array(q);
    for(const x of pos){const i=add[mul[a][x]][b];r[i]=(r[i]+1)%ell;}
    for(const x of neg){const i=add[mul[a][x]][b];r[i]=(r[i]+ell-1)%ell;}
    for(let i=0;i<q;i++){
      if(!r[i])continue;const k=r[i];
      if(!piv[i]){const c=inv[k];for(let j=i;j<q;j++)r[j]=r[j]*c%ell;piv[i]=r;if(++dim===target)return dim;break;}
      for(let j=i;j<q;j++)r[j]=(r[j]-k*piv[i][j])%ell;
      for(let j=i+1;j<q;j++)if(r[j]<0)r[j]+=ell;
    }
  }
  return piv.filter(Boolean).length;
}

function verify(p,n,h){
  const F=field(p,n),{q,add,mul,pow,neg}=F,l=h+1;
  let state=0x91ac425b, rand=()=>((state=(Math.imul(1664525,state)+1013904223)>>>0) / 4294967296);
  const exps=[l];for(let j=1;2*j<=n;j++)exps.push(1+p**j);
  const sm=(a,k)=>a.reduce((s,x)=>add[s][pow(x,k)],0);
  for(let attempt=1;attempt<=50000;attempt++){
    const S=new Set;while(S.size<l)S.add(Math.floor(rand()*q));
    const A=[...S].sort((a,b)=>a-b),fib=Array.from({length:q},()=>[]);
    for(let x=0;x<q;x++){let f=1;for(const a of A)f=mul[f][add[x][neg(a)]];fib[f].push(x);}
    for(let t=1;t<q;t++){
      const B=fib[t];if(B.length!==l)continue;
      const ds=exps.map(k=>add[sm(A,k)][neg(sm(B,k))]);if(ds.includes(0))continue;
      for(let k=1;k<=h;k++)if(sm(A,k)!==sm(B,k))throw Error('invalid balanced relation');
      const wanted=q-1-h*n;
      const rf=q<=169?rank(F,[[A,B]],p,wanted):null;
      const rz=q<=169?rank(F,[[A,B]],101,q-1):null;
      if(rf!==null&&(rf!==wanted||rz!==q-1))throw Error('orbit rank mismatch');
      return {p,n,h,q,irreducible_coefficients_low_first:F.poly,attempts:attempt,left:A,right:B,frobenius_and_next_powers:exps,discrepancies:ds,orbit_rank_mod_p:rf,orbit_rank_mod_101:rz};
    }
  }
  throw Error('deterministic search budget exhausted at '+[p,n,h]);
}
function run(){return [[5,2,2],[7,2,4],[13,2,4],[11,2,6],[11,2,7],[7,3,4],[5,4,3]].map(a=>verify(...a))}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(run(),null,2));
