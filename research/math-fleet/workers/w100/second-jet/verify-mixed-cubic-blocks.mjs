// Reproduce all fourteen exact unrestricted quartic minors.
function verifyBlocks() {
  const p=1009, mod=x=>((x%p)+p)%p;
  function inv(x){let result=1,n=p-2;while(n){if(n&1)result=result*x%p;x=x*x%p;n>>=1}return result}
  function determinant(input) {
    const a=input.map(r=>Int32Array.from(r));let det=1;
    for(let i=0;i<a.length;i++){
      let k=i;while(k<a.length&&!a[k][i])++k;
      if(k===a.length)return 0;
      if(k!==i){[a[i],a[k]]=[a[k],a[i]];det=mod(-det)}
      const t=a[i][i];det=det*t%p;const u=inv(t);
      for(let j=i+1;j<a.length;j++){const h=a[j][i]*u%p;if(h)for(let l=i;l<a.length;l++)a[j][l]=mod(a[j][l]-h*a[i][l])}
    }
    return det;
  }
  function check(types) {
    let state=5849;const next=()=>((state=state*48271%2147483647)%13)-6;
    const group=[],size=types.length;
    types.forEach((t,i)=>{group.push(i);if(t==='C')group.push(i)});
    const n=group.length,zero=()=>Array(n).fill(0);
    function product(x,y) {
      const z=zero();let a=0;
      for(const t of types){if(t==='C'){z[a]=x[a]*y[a]-x[a+1]*y[a+1];z[a+1]=-x[a]*y[a+1]-x[a+1]*y[a];a+=2}
        else {z[a]=(t==='R'?1:0)*x[a]*y[a];++a}}
      return z;
    }
    const columns=[];
    for(let l=0;l<n;l++)for(let i=0;i<n;i++)for(let j=i;j<n;j++)for(let k=j;k<n;k++){
      if(new Set([l,i,j,k].map(a=>group[a])).size!==size)continue;
      const orderings=new Map();
      for(const a of [[i,j,k],[i,k,j],[j,i,k],[j,k,i],[k,i,j],[k,j,i]])orderings.set(a.join(','),a);
      columns.push([l,[...orderings.values()]]);
    }
    const nr=columns.length,pivot=Array(nr),witness=[],rows=[];
    for(let sample=0;sample<200&&rows.length<nr;sample++) {
      const x=Array.from({length:n},next),f=product(x,x),r=Array.from({length:n},()=>new Int32Array(nr));
      columns.forEach(([l,orders],j)=>{const g=zero(),d=zero();
        for(const [o,a,b] of orders){g[o]+=x[a]*x[b];d[o]+=x[a]*f[b]}
        const v=product(x,g);
        for(let i=0;i<n;i++)r[i][j]=mod(2*x[l]*v[i]+5*f[l]*g[i]-4*x[l]*d[i]);
      });
      r.forEach((orig,component)=>{const row=Int32Array.from(orig);
        for(let i=0;i<nr;i++){const a=row[i];if(!a)continue;
          if(!pivot[i]){const u=inv(a);for(let j=i;j<nr;j++)row[j]=row[j]*u%p;
            pivot[i]=row;witness.push([sample,component]);rows.push(orig);break}
          for(let j=i;j<nr;j++)row[j]=mod(row[j]-a*pivot[i][j]);}
      });
    }
    const det=rows.length===nr?determinant(rows):0;
    return {blocks:types.join(''),columns:nr,rank:rows.length,determinantMod1009:det,witness};
  }
  const result=[];
  for(let total=1;total<=4;total++)for(let c=0;c<=total;c++){
    const r=check([...Array(total-c).fill('R'),...Array(c).fill('C')]);
    if(!r.determinantMod1009)throw Error('singular '+r.blocks);
    result.push(r);
  }
  return {prime:p,seedPerBlock:5849,cases:result};
}

console.log(JSON.stringify(verifyBlocks(), null, 2));
