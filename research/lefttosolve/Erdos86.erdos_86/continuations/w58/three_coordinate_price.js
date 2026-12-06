'use strict';
const assert=require('node:assert/strict');
const seq=n=>Array.from({length:n},(_,i)=>i);
const pop=x=>{let s=0;while(x){s++;x&=x-1;}return s;};
function cube(n) {
  const I=seq(n),V=seq(1<<n),edges=I.map(()=>Array(V.length));let E=0;
  for(const i of I)for(const x of V)if(!(x>>i&1))edges[i][x]=edges[i][x^(1<<i)]=E++;
  const faces=[],triples=[];
  for(const i of I)for(const j of I.slice(i+1))for(const x of V)if(!(x&((1<<i)|(1<<j))))
    faces.push([i,j,[edges[i][x],edges[j][x],edges[i][x^(1<<j)],edges[j][x^(1<<i)]]]);
  for(const i of I)for(const j of I.slice(i+1))for(const k of I.slice(j+1))for(const x of V)if(!(x&((1<<i)|(1<<j)|(1<<k))))
    triples.push([i,j,k].map((a,h)=>{const [b,c]=[i,j,k].filter(z=>z!==a);
      return [x,x^(1<<b),x^(1<<c),x^(1<<b)^(1<<c)].map(y=>edges[a][y]);}));
  return {n,I,V,E,edges,faces,triples};
}
function record(C,h){
  const {n,I,V,edges,faces,triples,E}=C;
  const totals=I.map(i=>V.reduce((z,x)=>z+h[edges[i][x]],0));
  const p2=h.reduce((z,t)=>z+t,0)*2/E, odd=I.map(()=>I.map(()=>0));
  let empty=0,full=0;
  for(const [i,j,idx] of faces){
    const e=idx.reduce((z,k)=>z+h[k],0);empty+=+(e===0);full+=+(e===4);odd[i][j]+=e%2;
  }
  let D=0,G=0;
  for(const tr of triples){const a=tr.map(ids=>ids.reduce((s,k)=>s^h[k],0));D+=a.reduce((s,t)=>s+t,0);G+=(a[0]^a[1])+(a[1]^a[2])+(a[2]^a[0]);}
  const M=V.length/4;
  let amb=0;for(const i of I)for(const j of I.slice(i+1))amb+=Math.min(odd[i][j],M-odd[i][j]);
  let pos=0;for(const t of totals)pos+=Math.max(0,2*t-V.length);
  if(!full){
    // mu^2 <= 1/n + mean parity ambiguity, both sides scaled to integers.
    assert.ok(pos**2*faces.length <= n*V.length**2*faces.length+n*n*V.length**2*amb);
    const sum=h.reduce((a,b)=>a+b,0),F=faces.length;
    assert.ok((2*sum*F+E*empty-E*F)*n*V.length <= pos*E*F+n*V.length*E*amb);
    if(!G){assert.ok(totals.reduce((s,t)=>s+Math.max(0,2*t-V.length)**2,0)<=V.length**2);}
  }
  return {empty,full,D,G,amb,pos,p2};
}
function tensorPad(n,C,h){
  const q=cube(n);
  const out=Array(q.E);
  for(const i of q.I)for(const x of q.V)if(!(x>>i&1)){
    out[q.edges[i][x]]=i<C.n?h[C.edges[i][x&((1<<C.n)-1)]]:pop(x)%2;
  }
  return record(q,out);
}
function main(){
  const C=cube(3),affine=[];
  for(let code=0;code<512;code++){
    const h=Array(12);let c=code;
    for(const i of C.I){const coeff=c&7;c>>=3;const j=C.I.filter(t=>t!==i);
      for(const x of C.V)h[C.edges[i][x]]=(coeff&1)^((coeff>>1&1)*(x>>j[0]&1))^((coeff>>2&1)*(x>>j[1]&1));}
    const r=record(C,h),mask=h.reduce((s,t,k)=>s|(t<<k),0),ones=C.I.filter(i=>C.V.every(x=>h[C.edges[i][x]])).length;
    assert.ok((r.p2+r.empty/6-1)*6<=r.full+2*ones+1e-9);
    affine.push([mask,ones]);
  }
  let graphs=0,robust=0,taylor=0,restriction=0,curlFlat=0;
  for(let mask=0;mask<4096;mask++){
    const h=seq(12).map(i=>(mask>>i)&1),r=record(C,h);
    if(r.full)continue;graphs++;curlFlat+=+(r.G===0);
    for(const [g,ones] of affine){
      const err=pop(g^mask);
      assert.ok(ones<=1||ones<=err);
      // excess=(pop(mask)+empty-6)/6, delta=err/12.
      assert.ok(2*(pop(mask)+r.empty-6)<=4+14*err);robust++;
    }
    for(const i of C.I){const oth=C.I.filter(t=>t!==i);
      for(const y of C.V)for(const z of C.V){
        let predicted=h[C.edges[i][y]];
        for(const j of oth)if((z^y)>>j&1)predicted^=h[C.edges[i][y]]^h[C.edges[i][y^(1<<j)]];
        const expected=oth.every(j=>(z^y)>>j&1)?C.triples[0][i].reduce((s,e)=>s^h[e],0):0;
        assert.equal(predicted^h[C.edges[i][z]],expected);taylor++;
      }
    }
    for(const m of [4,5]){
      const p=tensorPad(m,C,h);
      assert.equal(p.full,0);assert.equal(p.D,r.D*2**(m-3));assert.equal(p.G,r.G*2**(m-3));
      assert.equal(p.empty,r.empty*2**(m-3));restriction++;
    }
  }
  return {graphs,affineApproximants:affine.length,robust,taylor,paddingChecks:restriction,zeroCurlVariation:curlFlat};
}
function derivativeTaylor(){
  const bits=3, points=seq(1<<bits);
  let tests=0;
  for(const mask of seq(1<<points.length)){
    const value=x=>(mask>>x)&1;
    const derivative=(x,S)=>points.reduce((v,a)=>(a&~S)?v:(v^value(x^a)),0);
    for(const base of points)for(const flips of points)for(const k of [1,2,3]){
      let low=0,high=0;
      for(const S of points)if(!(S&~flips)){
        if(pop(S)<k)low^=derivative(base,S);
        if(pop(S)===k){
          const least=S&-S;
          high^=derivative(base^(flips&(least-1)),S);
        }
      }
      assert.equal(low^high,value(base^flips));tests++;
    }
  }
  return tests;
}
process.stdout.write(JSON.stringify({...main(),higherTaylorChecks:derivativeTaylor()},null,2)+'\n');
