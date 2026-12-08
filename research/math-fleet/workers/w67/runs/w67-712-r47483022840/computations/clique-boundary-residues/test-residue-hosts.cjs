'use strict';
function choose(n,k) { if(k<0||k>n)return 0;let x=1;for(let i=1;i<=k;i++)x=x*(n-i+1)/i;return Math.round(x) }
function subsets(n,k) {
  const rows=[];
  function visit(a,start) {if(a.length===k){rows.push(a.slice());return}for(let i=start;i<=n-k+a.length;i++){a.push(i);visit(a,i+1);a.pop()}}
  visit([],0);return rows;
}
function remove(a,i){return a.slice(0,i).concat(a.slice(i+1)).join(',')}
function run(){
  const receipt={physicalFamilies:0,exhaustiveFamilies:0,localHosts:0,simplexFaces:0,coreDegrees:0,
    firstMoment:0,varianceIdentities:0,localResidues:0,finitePolynomials:0,
    strictEndpointRanks:[],rankEightExample:null};
  let seed=41712;const random=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};
  function assert(p,msg){if(!p)throw Error(msg)}
  function inputs(r,s,t,draws) {
    const n=r+s,m=n-r+1,es=subsets(n,s),fs=subsets(n,s-1),cs=subsets(n,s+1),hs=subsets(n,s-t);
    const E=new Map(es.map((row,i)=>[row.join(','),i])),F=new Map(fs.map((row,i)=>[row.join(','),i]));
    const facets=es.map(e=>e.map((_,i)=>F.get(remove(e,i))));
    const blocks=fs.map(()=>[]);facets.forEach((v,i)=>v.forEach(f=>blocks[f].push(i)));
    const links=cs.map(e=>e.map((_,i)=>E.get(remove(e,i))));
    const hosts=hs.map(h=>fs.map((f,i)=>h.every(v=>f.includes(v))?i:-1).filter(i=>i>=0));
    const B=choose(r+t,t-1), c=(t-B%t)%t, eps=BigInt(es.length), I=BigInt(cs.length),V=BigInt(fs.length);
    const small=es.length<=15, bound=small?2**es.length:draws;
    for(let h=0;h<bound;h++) {
      const present=es.map((_,j)=>small?!!(h&(1<<j)):h===0?false:h===1?true:(random()>>>16)%13>=h%9);
      if(!small)for(const list of blocks)if(list.every(i=>present[i]))present[list[random()%list.length]]=false;
      const edge=present.filter(Boolean).length, i=blocks.map(list=>list.reduce((x,e)=>x+Number(present[e]),0));
      if(i.some(a=>a>r))continue;
      receipt.physicalFamilies++;if(small)receipt.exhaustiveFamilies++;
      const d=links.map(list=>list.reduce((x,e)=>x+Number(present[e]),0)),sumBig=x=>x.reduce((a,b)=>a+BigInt(b),0n);
      const A=BigInt(edge),R=BigInt(r),M=BigInt(m),C=BigInt(c),N=BigInt(B);
      const varSum=sumBig(d.map(x=>x*x)),defect=sumBig(i.map(x=>x*(r-x)));
      const pairs=sumBig(i.map(x=>x*(x-1)));
      assert(sumBig(d)===R*A && sumBig(i)===A*BigInt(n-r),'first moments');receipt.firstMoment++;
      assert((varSum-sumBig(d))*V*R*(R+1n)===pairs*I*M*(M-1n),'physical facet/codegree identity');
      assert(I*varSum>=sumBig(d)**2n,'discrete variance');receipt.varianceIdentities++;
      receipt.simplexFaces+=i.length;receipt.coreDegrees+=d.length;
      for(const fsIn of hosts){
        assert(fsIn.length===B,'host size');
        const a=fsIn.map(q=>r-i[q]),mass=a.reduce((x,y)=>x+y,0);
        assert((B+mass)%t===0&&mass>=c,'missing-edge multiple');
        if(c>0)assert(a.reduce((x,y)=>x+y*(r+c-y),0)>=r*c,'residue charge');
        receipt.localHosts++;receipt.localResidues++;
      }
      if(c>0){
        assert(C*R*eps*V <= N*(C*(R*eps-(R+1n)*A)*V+defect*eps),'averaged charge');
        const L=(M-1n)*C*R*eps**2n;
        const H=(M-1n)*C*(R*eps**2n-(R+1n)*A*eps)+(M-1n)*(R+1n)*(R-1n)*A*eps
          -R*(R+1n)*(M*A**2n-A*eps);
        assert(L<=N*H,'finite scalar polynomial');receipt.finitePolynomials++;
      }
      if(r===8 && t===3 && h===1)receipt.rankEightExample={order:n,present:edge,possible:es.length,
        localBoundaryLoss:Number(defect),squareCodegreeSum:Number(varSum),physicalSimplexFaces:fs.length};
    }
  }
  for(let r=2;r<=9;r++){inputs(r,2,2,12);inputs(r,3,2,13);inputs(r,3,3,17);inputs(r,4,3,8)}
  for(const r of [14,20,26,32])inputs(r,3,3,6);
  for(let r=8;r<=300;r+=6) {
    const B=choose(r+3,2);assert(B%3===1&&r*r>B,'even rank strict endpoint');
    receipt.strictEndpointRanks.push(r);
  }
  return receipt;
}
module.exports={run};
if(require.main===module)console.log(JSON.stringify(run(),null,2));
