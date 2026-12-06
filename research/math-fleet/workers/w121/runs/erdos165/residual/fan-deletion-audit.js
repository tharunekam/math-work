"use strict";
function runAudit(){
  const pc=(x)=>{let c=0;while(x){x&=x-1;c++}return c};
  function fan(r, code){
    const n=3*r+2,A=Array(n).fill(0),arcs=Array.from({length:r},()=>Array(r).fill(false));
    const t=i=>2+3*i,x=i=>3+3*i,y=i=>4+3*i;
    const edge=(i,j)=>{A[i]|=1<<j;A[j]|=1<<i};
    edge(0,1);
    for(let i=0;i<r;i++){edge(0,x(i));edge(1,y(i));edge(t(i),x(i));edge(t(i),y(i))}
    for(let i=0;i<r;i++)for(let j=i+1;j<r;j++){
      let d=code%3;code=Math.floor(code/3);
      if(d!==1){arcs[i][j]=true;edge(x(i),y(j))}
      if(d!==0){arcs[j][i]=true;edge(x(j),y(i))}
    }
    return {n,A,arcs,t,x,y}
  }
  function rankDP(A){
    const R=new Uint8Array(1<<A.length);
    for(let m=1;m<R.length;m++){let bit=m&-m,i=31-Math.clz32(bit),rest=m^bit;R[m]=Math.max(R[rest],1+R[rest&~A[i]])}
    return R
  }
  function independent(A,m){for(let b=m;b;b&=b-1){let i=31-Math.clz32(b&-b);if(A[i]&m)return false}return true}
  function exactByIndependentSubsets(A){
    const R=new Uint8Array(1<<A.length),full=R.length-1;
    for(let i=0;i<=full;i++)if(independent(A,i)){let c=pc(i),rest=full^i;for(let x=rest;;x=(x-1)&rest){R[x|i]=Math.max(R[x|i],c);if(x===0)break}}
    return R
  }
  const result={fans:0,punctures:0,independentRankComparisons:0,profileComparisons:0,endpointAvoidingOptima:0,oneEndpointEqualityChecks:0,ambientGraphs:0,rankPreservingAmbientGraphs:0,exteriorGainChecks:0,formulaComparisons:0,redundantEdgeChecks:0,passed:false};
  function assert(v,m){if(!v)throw Error(m)}
  for(let r=0;r<=4;r++)for(let c=0;c<3**(r*(r-1)/2);c++){
    let {n,A,arcs,t,x,y}=fan(r,c),R=rankDP(A),full=R.length-1;
    result.fans++;
    assert(R[full]===r+1,"fan rank");
    if(r<=3){let Q=exactByIndependentSubsets(A);for(let m=0;m<=full;m++){assert(Q[m]===R[m],"independent rank");result.independentRankComparisons++}}
    let best=Array(r+2).fill(n+1);
    for(let z=0;z<=full;z++){
      let d=r+1-R[full^z],size=pc(z);
      result.punctures++;
      best[d]=Math.min(best[d],size);
      if(d>=1&&d<=r){
        assert(size>=3*d,"puncture lower");
        if(size===3*d&&(z&3)===0){
          for(let i=0;i<r;i++){let a=(z>>t(i))&1,b=(z>>x(i))&1,c=(z>>y(i))&1;assert(a===b&&b===c,"whole slot uniqueness")}
          result.endpointAvoidingOptima++
        }
      }
      // Check necessary AND sufficient one-endpoint characterization for
      // every candidate with a structurally admissible deletion pattern.
      if((z&3)===1||(z&3)===2){
        let endpoint=z&3,whole=0,partial=[],intact=[],other=false;
        for(let i=0;i<r;i++){let k=(z>>t(i))&7;if(k===7)whole++;else if(k===0)intact.push(i);else if(k===(endpoint===1?3:5))partial.push(i);else other=true}
        if(!other&&partial.length===1){
          let g=whole+1,i=partial[0];
          let dominance=intact.every(j=>endpoint===1?arcs[j][i]:arcs[i][j]);
          assert((R[full^z]<=r+1-g)===dominance,"one endpoint iff");
          result.oneEndpointEqualityChecks++
        }
      }
    }
    for(let g=0;g<=r+1;g++){let expected=g===r+1?n:3*g;assert(best[g]===expected,"exact profile");result.profileComparisons++}
  }
  // Independently construct actual ambient adjacency and compute rank
  // after deletion of each redundant fan cross edge, not just the formula.
  for(let r=1;r<=2;r++)for(let c=0;c<3**(r*(r-1)/2);c++){
    const {n,A,arcs,x,y}=fan(r,c),full=(1<<n)-1,R=rankDP(A);
    const options=[];for(let m=0;m<=full;m++)if(independent(A,m))options.push(m);
    const redundant=[];for(let i=0;i<r;i++)for(let j=0;j<r;j++)if(i!==j&&arcs[i][j]&&arcs[j][i])redundant.push([x(i),y(j)]);
    for(let p=0;p<options.length;p++)for(let q=p;q<options.length;q++){
      const ns=[options[p],options[q]],B=A.concat([0,0,0]),s=n,w=n+1;
      const edge=(i,j)=>{B[i]|=1<<j;B[j]|=1<<i};
      edge(s,w);edge(s,w+1);
      for(let k=0;k<2;k++)for(let i=0;i<n;i++)if(ns[k]>>i&1)edge(i,w+k);
      let actual=rankDP(B).at(-1);
      result.ambientGraphs++;
      function profile(RR){let max=0;for(let j=0;j<4;j++){let m=0;for(let k=0;k<2;k++)if(j>>k&1)m|=ns[k];let gain=pc(j)-(j?1:0);max=Math.max(max,1+gain+RR[full^m])}return max}
      assert(profile(R)===actual,"ambient formula");result.formulaComparisons++;
      if(actual!==r+2)continue;
      result.rankPreservingAmbientGraphs++;
      let U=ns[0]|ns[1];
      assert(pc(U)>=3,"positive gain core budget");result.exteriorGainChecks++;
      for(const [i,j] of redundant){
        const C=B.slice(),D=A.slice();C[i]&=~(1<<j);C[j]&=~(1<<i);D[i]&=~(1<<j);D[j]&=~(1<<i);
        let rr=rankDP(D),actual2=rankDP(C).at(-1);
        assert(profile(rr)===actual2,"deleted edge formula");result.formulaComparisons++;
        const witness=R[full^U]===r&&rr[full^U]===r+1;
        assert((actual2===r+3)===witness,"redundant edge iff");result.redundantEdgeChecks++;
      }
    }
  }
  result.passed=true;return result
}
console.log(JSON.stringify(runAudit(),null,2));
