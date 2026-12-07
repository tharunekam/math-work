function partitionRow(run, input, cap) {
  const B=10n**21n, top=Number(B), count={tests:0, speculativeNodes:0, leafNodes:0, maxLeaf:0, leaves:0, primeSplits:0, joins:0, nondeficient:0};
  function factors(fs){let u=1n,s=1n;for(const [p,e] of fs){const a=BigInt(p);u*=a**BigInt(e);s*=(a**BigInt(e+1)-1n)/(a-1n)}return [u,s]}
  function bound(fs,q,r){let v=factors(fs)[0], m=1n;for(let i=0;i<r;i++)m*=BigInt(q+2*i);return v*m}
  function cover(fs,r,p,z,K,known){
    const [u,s]=factors(fs);
    if(s>=2n*u){count.nondeficient++;return {kind:'nondeficient',fs,r,p,z}}
    let test=known;
    if(!test){test=run(fs,r,p,z,cap,K);count.tests++;count.speculativeNodes+=test.calls}
    if(test.ok&&test.calls<=cap){count.leaves++;count.leafNodes+=test.calls;count.maxLeaf=Math.max(count.maxLeaf,test.calls);return {kind:'leaf',fs,r,p,z,K,nodes:test.calls}}
    if(z-p>2){const width=z===top?Math.max(48,2*p):z-p;let d=Math.max(2,2*Math.floor(width/4)); if(z!==top)d=Math.min(d,z-p-2);const mid=p+d;
      if(!(p<mid&&mid<z))throw Error('split endpoints '+JSON.stringify({p,z,mid}));
      const left=cover(fs,r,p,mid,K),right=cover(fs,r,mid,z,K);
      count.joins++;return {kind:'interval',mid,left,right}}
    if(r<=2)throw Error('single last prime range failed '+JSON.stringify({fs,r,p,z,K,test}));
    if(z!==p+2||p%2!==1)throw Error('single endpoint '+p+' '+z);
    const cases=[];const min=bound(fs,p+2,r-1);let v=min*BigInt(p);for(let e=1;v<B;e++,v*=BigInt(p)){
      cases.push(cover([...fs,[p,e]],r-1,p+2,top,K));}
    count.primeSplits++;return {kind:'prime',cases}
  }
  const a=input.row;
  const tree=cover(a.prefix,a.remaining,a.first,a.stop,input.K,a);
  return {tree,count};
}
module.exports = {partitionRow};
