'use strict';
// Compare the star-digit formula against direct affine-orbit Gaussian elimination.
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


function audit(p,n,ell){
  const F=field(p,n),{q,pow}=F,roots=Array.from({length:q},(_,x)=>x).filter(x=>pow(x,ell)===1);
  if(roots.length!==ell)throw Error('roots of unity are incomplete');
  let dim=0;
  for(let d=0;d<q;d++){
    let remainders=new Set([0]),k=d,r=1,ok=true;
    for(let j=0;j<n&&ok;j++,r=r*p%ell){
      const v=k%p;k=Math.floor(k/p);
      for(let i=0;i<v&&ok;i++){
        const next=new Set(remainders);
        for(const u of remainders){let z=(u+r)%ell;if(z===0)ok=false;next.add(z);}
        remainders=next;
      }
    }
    if(ok)dim++;
  }
  const a=[Array(ell).fill(0),roots];
  const same=rank(F,[a],p,q-dim),other=rank(F,[a],101,q-1);
  if(same!==q-dim||other!==q-1)throw Error('rank disagrees');
  return {p,n,q,ell,mu:roots,scalar_dimension:dim,relation_rank_mod_p:same,relation_rank_mod_101:other};
}
function run(){return [[5,1,4],[5,2,3],[5,2,4],[5,3,4],[7,2,3],[7,2,4],[7,2,6],[11,2,3],[11,2,5],[13,2,7]].map(xs=>audit(...xs))}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(run(),null,2));
