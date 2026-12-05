import {writeFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';

// A quadratic parametrization through zero is a linear quotient of the nine
// linear and quadratic monomials on three variables. An injective rank-seven
// image has a two-dimensional kernel in these monomial coordinates.
export function veroneseData(){
  const block=243,N=19683,pow=[1,3,9,27,81,243,729,2187,6561],add=new Uint16Array(block*block),lo=new Uint8Array(N),hi=new Uint8Array(N),neg=new Uint16Array(N);
  for(let x=0;x<block;x++)for(let y=0;y<block;y++)add[x*block+y]=(x+y)%3+3*add[(x/3|0)*block+(y/3|0)];
  for(let x=0;x<N;x++){
    lo[x]=x%block;
    hi[x]=x/block|0;
  }
  const plus=(x,y)=>add[lo[x]*block+lo[y]]+block*add[hi[x]*block+hi[y]],minus=(x,y)=>plus(x,neg[y]);
  const digit=(x,j)=>Math.floor(x/pow[j])%3,sign=new Uint16Array(N);
  for(let x=0;x<N;x++)neg[x]=plus(x,x);
  for(let x=1;x<N;x++){
    let j=0;
    while(!digit(x,j))j++;
    sign[x]=digit(x,j)===1?x:neg[x];
  }
  const points=Array.from({length:27},(_,p)=>{
    const a=p%3,b=(p/3|0)%3,c=p/9|0;
    return [a,b,c,a*a,a*b,a*c,b*b,b*c,c*c].reduce((s,n,i)=>s+(n%3)*pow[i],0);
  });
  const D=new Uint8Array(N),ds=[];
  for(const a of points)for(const b of points)if(a!==b){
    const k=minus(a,b);
    if(D[k])throw Error('Veronese is not Sidon');
    D[k]=1;
    ds.push(k);
  }
  const witness=Array(N);
  for(let i=0;i<ds.length;i++)for(let j=0;j<i;j++){
    let a=ds[j],b=ds[i],k=minus(b,a);
    if(sign[k]!==k){
      [a,b]=[b,a];
      k=neg[k];
    }
    if(D[minus(a,k)])continue;
    const row=witness[k]||(witness[k]=[]);
    if(row.length<3)row.push(a);
  }
  return {N,pow,plus,minus,neg,sign,points,D,ds,witness,digit};
}

export function kernelPivotBlock(ctx,i,j,observe,checkIntrinsic=true){
  const {N,plus,minus,neg,sign,points,D,witness,digit,pow}=ctx,free1=[],free2=[];
  for(let a=i+1;a<9;a++)if(a!==j)free1.push(a);
  for(let b=j+1;b<9;b++)free2.push(b);
  function makeRow(piv,free){
    const ary=[pow[piv]];
    for(const l of free){
      const k=ary.length;
      for(let d=1;d<=2;d++)for(let u=0;u<k;u++)ary.push(ary[u]+d*pow[l]);
    }
    return ary;
  }
  const U=makeRow(i,free1),V=makeRow(j,free2),n=new Uint8Array(N),seen=new Int32Array(N),dirs=new Uint16Array(351),pure=new Uint16Array(27);
  let epoch=0;
  const count=[0,0,0,0,0,0,0],kept=[];
  const dmap=new Int32Array(N),totals=new Uint16Array(N);
  let de=0;
  const imageMap=new Int32Array(N);
  const positives=Array.from({length:N},()=>null),times=new Int32Array(N);
  let posEpoch=0;
  const vs=[0,0,0,0],list=new Uint16Array(8);
  for(const u of U)for(const v of V){
    count[0]++;
    vs[0]=u;
    vs[1]=v;
    vs[2]=plus(u,v);
    vs[3]=minus(u,v);
    if(vs.some(k=>D[k])){
      count[1]++;
      continue;
    }
    let ok=true;
    for(let p=0;p<4;p++){
      const k=sign[vs[p]],w=witness[k];
      if(!w)continue;
      for(const a of w){
        let any=false;
        for(let t=0;t<4;t++)if(t!==p&&(D[plus(a,vs[t])]||D[minus(a,vs[t])])){
          any=true;
          break;
        }
        if(!any){
          ok=false;
          break;
        }
      }
      if(!ok)break;
    }
    if(!ok){
      count[2]++;
      continue;
    }
    const uu=[0,neg[u],u],vv=[0,neg[v],v];
    for(let k=0;k<27;k++){
      const x=points[k];
      pure[k]=plus(plus(x,uu[digit(x,i)]),vv[digit(x,j)]);
    }  epoch++;
    let size=0;
    for(let a=1;a<27&&ok;a++)for(let b=0;b<a;b++){
      const raw=sign[minus(pure[a],pure[b])];
      if(!raw)throw Error('missed injection collision');
      if(seen[raw]!==epoch){
        seen[raw]=epoch;
        n[raw]=0;
        dirs[size++]=raw;
      }
      if(++n[raw]>3){
        ok=false;
        break;
      }
    }
    if(ok)for(let k=0;k<size;k++)if(n[dirs[k]]===2){
      ok=false;
      break;
    }
    if(!ok){
      count[3]++;
      continue;
    }count[4]++;
    if(!checkIntrinsic){
      kept.push([u,v]);
      continue;
    }
    const required=[];
    posEpoch++;
    for(let k=0;k<27;k++)imageMap[pure[k]]=posEpoch;
    for(let a=1;a<27;a++)for(let b=0;b<a;b++){
      const raw=minus(pure[a],pure[b]),k=sign[raw];
      if(n[k]===3){
        if(times[k]!==posEpoch){
          times[k]=posEpoch;
          positives[k]=[];
          required.push(k);
        }positives[k].push(raw===k?pure[a]:pure[b]);
      }
    }  de++;
    for(const k of required){
      const triple=positives[k],sum=plus(plus(triple[0],triple[1]),triple[2]);
      for(let a=1;a<3;a++)for(let b=0;b<a;b++){
        const d=sign[minus(triple[a],triple[b])];
        if(dmap[d]===de&&totals[d]!==sum){
          ok=false;
          break;
        }dmap[d]=de;
        totals[d]=sum;
      }
      if(!ok)break;
    }
    if(ok)for(let a=1;a<27&&ok;a++)for(let b=0;b<a;b++){
      const d=sign[minus(pure[a],pure[b])];
      if(dmap[d]===de&&imageMap[minus(totals[d],plus(pure[a],pure[b]))]!==posEpoch){
        ok=false;
        break;
      }
    }
    if(!ok){
      count[5]++;
      continue;
    }count[6]++;
    kept.push([u,v]);
  }
  if(observe)observe(i,j,count,kept);
  return {i,j,count,kept};
}

export function kernelOrbits(c,raw){
  const {plus,minus,sign,neg,digit,pow,points,N}=c,tf=[(x,y,z)=>[y,x,z],(x,y,z)=>[x,z,y],(x,y,z)=>[2*x,y,z],(x,y,z)=>[x+y,y,z],(x,y,z)=>[x+1,y,z]],tables=[];
  for(const gen of tf){
    const h=Array.from({length:27},(_,i)=>{
      const [x,y,z]=gen(i%3,(i/3|0)%3,i/9|0);
      return points[x%3+3*(y%3)+9*(z%3)];
    });
    const h0=h[0];
    for(let i=0;i<27;i++)h[i]=minus(h[i],h0);
    const a=[1,3,9],L=a.map(x=>neg[minus(h[x],h[2*x])]),Q=[];
    for(let i=0;i<3;i++)for(let j=i;j<3;j++)Q.push(i===j?neg[plus(h[a[i]],h[2*a[i]])]:minus(minus(h[a[i]+a[j]],h[a[i]]),h[a[j]]));
    const coeff=[...L,...Q],tbl=new Uint16Array(N);
    for(let i=1;i<N;i++){
      let j=0;
      while(!digit(i,j))j++;
      tbl[i]=plus(tbl[i-pow[j]],coeff[j]);
    }
    if(points.some((x,i)=>tbl[x]!==h[i]))throw Error('Generator check');
    tables.push(tbl);
  }
  function piv(u){
    let j=0;
    while(!digit(u,j))j++;
    return j;
  }
  function red(u,v){
    if(piv(v)<piv(u))[u,v]=[v,u];
    u=sign[u];
    const t=digit(v,piv(u));
    if(t)v=minus(v,t===1?u:neg[u]);
    v=sign[v];
    const t2=digit(u,piv(v));
    if(t2)u=minus(u,t2===1?v:neg[v]);
    return u*N+v;
  }
  const set=new Set(raw.map(([u,v])=>u*N+v)),seen=new Set(),out=[];
  for(const key of set){
    if(seen.has(key))continue;
    const queue=[key];
    seen.add(key);
    const rep=[key/N|0,key%N];
    for(let i=0;i<queue.length;i++){
      const u=queue[i]/N|0,v=queue[i]%N;
      for(const T of tables){
        const k=red(T[u],T[v]);
        if(!set.has(k))throw Error('Noninvariant input '+k+' from '+key);
        if(!seen.has(k)){
          seen.add(k);
          queue.push(k);
        }
      }
    }out.push({rep,size:queue.length});
  }
  return out;
}

if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [out]=process.argv.slice(2);if(!out)throw Error('Expected output file');
 const c=veroneseData(),rows=[],groups=[[],[],[]];
 for(let i=0;i<8;i++)for(let j=i+1;j<9;j++){
   const r=kernelPivotBlock(c,i,j);rows.push([i,j,r.count]);
   for(const k of r.kept)groups[Number(i<3)+Number(j<3)].push(k);
 }
 writeFileSync(out, JSON.stringify({rows,orbits:groups.map(g=>kernelOrbits(c,g))})+'\n');
}
