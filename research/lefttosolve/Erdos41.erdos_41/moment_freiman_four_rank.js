'use strict';
// Check the affine-orbit relation ranks over the true characteristic and another prime.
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
    }
    if(!found||n>3)throw Error('unimplemented extension');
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
function template(F,base){
  const {p,n,q,add,mul,pow,neg}=F;
  if(base&&p===5||q===5)return [[1,2,3,4],[0,0,0,0]];
  const limit=base?p:q;
  for(let a=1;a<limit;a++)for(let b=1;b<limit;b++){
    if(add[mul[a][a]][mul[b][b]]!==1)continue;
    let full=true;
    if(!base)for(let j=1;j<n;j++)if(pow(a,p**j)===a&&pow(b,p**j)===b)full=false;
    if(full)return [[1,neg(1),0,0],[a,neg(a),b,neg(b)]];
  }
  throw Error('no circle template');
}
function rank(F,templates,ell) {
  const {q,add,mul}=F,piv=Array(q),inv=Array(ell).fill(0);inv[1]=1;
  for(let i=2;i<ell;i++)inv[i]=(ell-Math.floor(ell/i)*inv[ell%i]%ell)%ell;
  for(const [pos,neg] of templates)for(let a=1;a<q;a++)for(let b=0;b<q;b++){
    const r=new Int16Array(q);
    for(const x of pos){const i=add[mul[a][x]][b];r[i]=(r[i]+1)%ell;}
    for(const x of neg){const i=add[mul[a][x]][b];r[i]=(r[i]+ell-1)%ell;}
    for(let i=0;i<q;i++){
      if(!r[i])continue;const k=r[i];
      if(!piv[i]){const c=inv[k];for(let j=i;j<q;j++)r[j]=r[j]*c%ell;piv[i]=r;break;}
      for(let j=i;j<q;j++)r[j]=(r[j]-k*piv[i][j])%ell;
      for(let j=i+1;j<q;j++)if(r[j]<0)r[j]+=ell;
    }
  }
  return piv.filter(Boolean).length;
}
function inspect(p,n){
  const f=field(p,n),global=template(f,false),prime=template(f,true),all=n===1?[global]:[global,prime];
  for(const [a,b] of all)for(let k=1;k<=3;k++){
    const s=t=>t.reduce((v,x)=>f.add[v][f.pow(x,k)],0);
    if(s(a)!==s(b))throw Error('invalid template');
  }
  const q=f.q, same=rank(f,all,p),other=rank(f,all,101),single=rank(f,[global],p);
  if(same!==q-1-3*n||single!==same||other!==q-1)throw Error('rank mismatch');
  return {p,n,q,modulus:f.poly,global_template:global,prime_template:prime,rank_mod_p:same,single_orbit_rank_mod_p:single,rank_mod_101:other};
}
function run(){return [[5,1],[7,1],[11,1],[13,1],[17,1],[19,1],[5,2],[7,2],[5,3]].map(([p,n])=>inspect(p,n));}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(run(),null,2));
