// Reproduce the unrestricted quartic minors and the explicit radical mode.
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
    const pivotColumns=[];for(let i=0;i<nr;i++)if(pivot[i])pivotColumns.push(i);
    const square=rows.map(row=>pivotColumns.map(j=>row[j]));
    const det=determinant(square);
    return {blocks:types.join(''),columns:nr,rank:rows.length,determinantMod1009:det,witness,pivotColumns};
  }
  const result=[];
  for(let total=1;total<=4;total++)for(let c=0;c<=total;c++){
    const r=check([...Array(total-c).fill('R'),...Array(c).fill('C')]);
    if(!r.determinantMod1009)throw Error('singular '+r.blocks);
    result.push(r);
  }
  const radicalCases=[];
  for(let total=1;total<=4;total++)for(let z=1;z<=total;z++)for(let c=0;c<=total-z;c++){
    const types=[...Array(total-z-c).fill('R'),...Array(c).fill('C'),...Array(z).fill('Z')];
    const r=check(types), expected=z===total?0:r.blocks==='CZ'?r.columns-1:r.columns;
    if(r.rank!==expected||!r.determinantMod1009)throw Error('unexpected rank '+r.blocks);
    radicalCases.push(r);
  }
  const c=(u,v)=>[u[0]*v[0]-u[1]*v[1],-u[0]*v[1]-u[1]*v[0]];
  const quarterTurn=u=>[-u[1],u[0]];
  const inner=(u,v)=>u[0]*v[0]+u[1]*v[1];
  // The jet is scaled by three. Its only nonzero entries use one radical slot.
  function jet(l,u,v,w) {
    const normal=[u,v,w].filter(i=>i===2).length;
    const e=[[1,0],[0,1]];
    if(l===2&&normal===0)return -inner(quarterTurn(c(e[u],e[v])),e[w]);
    if(l<2&&normal===1){const [i,j]=[u,v,w].filter(x=>x!==2);return 3*inner(c(quarterTurn(e[l]),e[i]),e[j]);}
    return 0;
  }
  function applied(dir,u,v){return [0,1,2].map(k=>{let r=0;for(let l=0;l<3;l++)for(let i=0;i<3;i++)for(let j=0;j<3;j++)r+=jet(l,i,j,k)*dir[l]*u[i]*v[j];return r});}
  for(let a=-2;a<=2;a++)for(let b=-2;b<=2;b++)for(let n=-2;n<=2;n++){
    const x=[a,b,n],f=[...c(x,x),0],g=applied(x,x,x),cg=[...c(x,g),0],hg=applied(f,x,x),gf=applied(x,x,f);
    if(cg.some((v,i)=>2*v+5*hg[i]-4*gf[i]!==0))throw Error('explicit CZ mode');
  }
  return {prime:p,seedPerBlock:5849,cases:result,radicalCases,integerCZGridPoints:125};
}

console.log(JSON.stringify(verifyBlocks(), null, 2));
