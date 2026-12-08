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
    strictEndpointRanks:[],rankEightExample:null,forestHosts:0,missingIncidences:0,incidentCauchyChecks:0,adjacentPairs:0,treeEdgeChecks:0,rankEightRoot:null,singletonParityHosts:0,conditionalTangencies:0,cleanCoverChecks:0,cleanOverlapChecks:0,extensionSteps:0,dirtySingletonHosts:0,rankEightJointTests:0};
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
    const makeTree=(host)=>{
      const local=Array.from({length:n},(_,i)=>i).filter(v=>!host.includes(v)),idx=new Map;
      const pair=(i,j)=>F.get(host.concat(local[i],local[j]).sort((a,b)=>a-b).join(','));
      if(t!==3)return [];
      const list=[];
      for(let j=1;j<local.length;j++)for(let i=0;i<j;i++){
        const v=pair(i,j);idx.set(v,1);
        if(i!==0)list.push([v,pair(0,j)]);else if(j!==1)list.push([v,pair(0,1)]);
      }
      assert(idx.size===B&&list.length===B-1,'connected explicit tree');
      return list;
    };
    const trees=hs.map(makeTree);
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
      for(const [hi,fsIn] of hosts.entries()){
        assert(fsIn.length===B,'host size');
        const a=fsIn.map(q=>r-i[q]),mass=a.reduce((x,y)=>x+y,0);
        assert((B+mass)%t===0&&mass>=c,'missing-edge multiple');
        if(c>0)assert(a.reduce((x,y)=>x+y*(r+c-y),0)>=r*c,'residue charge');
        if(c===2 && t===3){
          const marks=fsIn.filter(q=>r-i[q]>=2);
          const both=trees[hi].filter(([x,y])=>r-i[x]>=2&&r-i[y]>=2).length;
          assert((marks.length===0?0:marks.length-1)>=both,'induced forest');
          if(r%2===0) {
            const single=fsIn.filter(q=>r-i[q]===1);
            const degree=new Map();
            for(const f of fsIn)for(const v of fs[f])if(!hs[hi].includes(v))degree.set(v,(degree.get(v)||0)+r-i[f]);
            for(const d of degree.values())assert(d%2===0,'vertex handshaking once the excess is taken');
            if(!marks.length)assert(single.length>=5,'singleton even graph');
            const charge=a.reduce((x,y)=>x+y*(r+2-y),0);
            assert(5*charge>=10*r*(1+both)+(3*r+5)*single.length,'singleton credit');
            assert(5*marks.length+single.length>=5*(1+both),'marked abundance');
            receipt.singletonParityHosts++;
          }
          assert(a.reduce((x,y)=>x+y*(r+2-y),0)>=2*r*(1+both),'one plus induced forest');
          receipt.forestHosts++; receipt.treeEdgeChecks+=trees[hi].length;
        }
        receipt.localHosts++;receipt.localResidues++;
      }
      if(c===2 && t===3){
        const list=facets.map(out=>out.filter(f=>r-i[f]>=2).length),h=BigInt(n-r);
        const absent=list.filter((_,j)=>!present[j]),Z=sumBig(absent),sl=sumBig(absent.map(x=>x*x));
        const dsum=sumBig(i.map(x=>r-x)),W=sumBig(i.map(x=>x*(r-x)));
        assert(sl*(eps-A)>=Z*Z,'conditional second moment');
        const NE=sumBig(list.map(x=>x*(x-1)));
        assert((NE+Z)*(eps-A)>=Z**2n,'distinct extension bound');
        const nm=eps*h;
        assert(R*Z*V*(R-1n)>=(dsum*(R-1n)-W)*nm,'incident mark charge');
        // Average of labelled spanning-tree scores evaluated through uniform adjacent endpoints.
        const L=(2n*dsum+W)*N*eps*h*(h-1n);
        const H=2n*R*V*(eps*h*(h-1n)+(N-1n)*NE);
        assert(L>=H,'averaged neighbouring marked faces');
        if(r%2===0){
          const mark=BigInt(i.filter(x=>r-x>=2).length),sg=BigInt(i.filter(x=>r-x===1).length),
              Wp=sumBig(list.filter((_,j)=>present[j])),clean=BigInt(i.length)-mark-sg;
          assert(Z+Wp===BigInt(r+1)*mark,'two-colour marginals');
          // The clean r+1 faces form an r+3-clique-free family: de Caen on the second level.
          const cover=BigInt(choose(r+2,2)); assert(BigInt(n+1-r-3)*V<=cover*h*(mark+sg),'finite clean-face cover');
          receipt.cleanCoverChecks++;
          for(const [u,v,L] of [[17n*52n,25n,6500n],[137582n,5595n,1000000n],[0n,0n,1n],[1n,1n,2n]]){
            const tangent=2n*L*(u*Z+v*Wp)-h*((eps-A)*u*u+A*v*v);
            assert((NE+sumBig(list))*L*L>=h*tangent,'conditional coloured tangent');
            receipt.conditionalTangencies++;
          }
          
          // A clean facet has one missing subface and r present subfaces. Direct marginals:
          const cleanExt=facets.map(qs=>qs.filter(j=>r-i[j]===0).length);
          const ca=sumBig(cleanExt.filter((_,j)=>!present[j])),cp=sumBig(cleanExt.filter((_,j)=>present[j]));
          assert(ca===clean&&cp===R*clean,'colour marginals of clean facets');
          if(A&&A<eps)assert(sumBig(cleanExt.map(x=>x*x))*A*(eps-A)>=ca*ca*A+cp*cp*(eps-A),'two-colour clean overlap');
          receipt.cleanOverlapChecks++;
          // Use the enlarged clean family a<=1 for two successive exact deletion comparisons.
          const level1=fs.map((_,j)=>r-i[j]<=1), nextSets=subsets(n,s-2), third=subsets(n,s-3);
          const level2=nextSets.map(q=>fs.every((f,j)=>!q.every(x=>f.includes(x))||level1[j]));
          const level3=third.map(q=>fs.every((f,j)=>!q.every(x=>f.includes(x))||level1[j]));
          const rows=[[fs,level1,nextSets,level2],[nextSets,level2,third,level3]];
          for(const [small,flags,big,ok] of rows) {
            const k=n-small[0].length, count=flags.filter(Boolean).length,next=ok.filter(Boolean).length;
            let mixed=0;
            for(const Q of big) {
              const x=small.filter((e,j)=>flags[j]&&Q.every(v=>e.includes(v))).length;
              mixed+=x*(k+1-x);
            }
            const lhs=BigInt(mixed)*BigInt(small.length);
            const rhs=BigInt(k-r)*BigInt(k+1)*(BigInt(count)*BigInt(big.length)-BigInt(next)*BigInt(small.length));
            assert(lhs>=rhs,'dirty witness survives the appropriate number of deletions');
            receipt.extensionSteps++;
          }
          const cleanH=BigInt(level3.filter(Boolean).length),AB=BigInt(third.length);
          assert(5n*cleanH*V<=N*sg*AB,'all-clean host has at least five singleton defects');
          receipt.dirtySingletonHosts+=Number(cleanH);
          const lx=level1.filter(Boolean).length, ce=facets.map(qs=>qs.filter(j=>level1[j]).length);
          const miss=sumBig(ce.filter((_,j)=>!present[j])), pres=sumBig(ce.filter((_,j)=>present[j]));
          assert(miss===BigInt(lx)+sg&&pres===R*BigInt(lx)-sg,'singleton-shifted clean incidences');
          if(r===8)receipt.rankEightJointTests++;
        }
        receipt.missingIncidences+=Number(Z);receipt.incidentCauchyChecks++;receipt.adjacentPairs+=Number(NE);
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
  const scale=10n**24n;
  const score=n=>(scale-n)*(55n*(16n*scale**2n+45n*n*scale-72n*n*n)-16n*scale**2n)*512n-108n*scale**3n;
  let lo=4n*scale/5n,hi=7n*scale/8n;
  assert(score(lo)>0n&&score(hi)<0n,'bracket');while(hi-lo>1n){const m=(hi+lo)/2n;if(score(m)>=0n)lo=m;else hi=m}
  receipt.rankEightRoot={denominator:String(scale),lo:String(lo),hi:String(hi),positiveAtLo:score(lo)>0n,negativeAtHi:score(hi)<0n};
  return receipt;
}
module.exports={run};
if(require.main===module)console.log(JSON.stringify(run(),null,2));
