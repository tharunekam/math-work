"use strict";
function audit(){
  const pop=x=>{let c=0;while(x){x&=x-1;c++}return c};
  const triples=r=>{const H=[];for(let i=0;i<r;i++)for(let j=i+1;j<r;j++)for(let k=j+1;k<r;k++)H.push([i,j,k]);return H};
  const result={semicomplete_graphs:0,triple_rank_checks:0,classification_checks:0,maximal_thinning_checks:0,ambient_exact_rank_checks:0,ambient_triangle_checks:0,ambient_private_support_checks:0,exterior_gain_checks:0,by_r:{},passed:false};
  function check(x,msg){if(!x)throw new Error(msg)}
  function exactFanRank(r,A,H) {
    const full=(1<<r)-1,h=H.reduce((b,i)=>b|(1<<i),0);
    // Enumerate every possible X. For each X it is optimal to take
    // every allowed Y: adding y can replace at most its own t.
    let best=0;
    for(let X=0;X<=full;X++){
      let forbidden=0;
      for(let i=0;i<r;i++)if(X&(1<<i))forbidden|=A[i];
      const Y=full&~forbidden,T=full&~(h|X|Y);
      best=Math.max(best,pop(X)+pop(Y)+pop(T));
    }
    return best;
  }
  function degreeData(r,A) {
    const ins=Array(r).fill(0),outs=Array(r).fill(0);
    let singles=0;
    for(let i=0;i<r;i++)for(let j=0;j<r;j++)if((A[i]&(1<<j))&&!(A[j]&(1<<i))){outs[i]++;ins[j]++;singles++}
    return {ok:ins.every(x=>x<=1)&&outs.every(x=>x<=1),singles};
  }
  function buildAmbient(r,A,Hs) {
    const n=2+3*r+3*Hs.length, adj=Array(n).fill(0n);
    const t=i=>2+3*i,x=i=>3+3*i,y=i=>4+3*i;
    const s=h=>2+3*r+3*h,p=h=>s(h)+1,q=h=>s(h)+2;
    const edge=(i,j)=>{adj[i]|=1n<<BigInt(j);adj[j]|=1n<<BigInt(i)};
    edge(0,1);
    for(let i=0;i<r;i++){edge(0,x(i));edge(1,y(i));edge(t(i),x(i));edge(t(i),y(i));for(let j=0;j<r;j++)if(A[i]&(1<<j))edge(x(i),y(j))}
    for(let h=0;h<Hs.length;h++){edge(s(h),p(h));edge(s(h),q(h));edge(p(h),0);edge(q(h),1);for(const i of Hs[h])edge(p(h),t(i));for(let k=h+1;k<Hs.length;k++)edge(p(h),q(k))}
    return {n,adj,t,x,y,s,p,q};
  }
  function alpha(n,adj) {
    const bit=Array.from({length:n},(_,i)=>1n<<BigInt(i)),memo=new Map([[0n,0]]);
    // Exact include/exclude recurrence, independent of the slot argument.
    function rec(mask) {
      const hit=memo.get(mask);if(hit!==undefined)return hit;
      let v=-1,degree=-1;
      for(let i=0;i<n;i++)if(mask&bit[i]){
        let z=mask&adj[i],d=0;while(z){z&=z-1n;d++}
        if(d>degree){v=i;degree=d}
      }
      let value;
      if(degree===0){let z=mask;value=0;while(z){z&=z-1n;value++}}
      else {const rest=mask&~bit[v];value=Math.max(rec(rest),1+rec(rest&~adj[v]))}
      memo.set(mask,value);return value;
    }
    return rec((1n<<BigInt(n))-1n);
  }
  function ambientAudit(r,A,Hs,ok,exterior){
    const {n,adj,t,x,y,s,p,q}=buildAmbient(r,A,Hs),m=Hs.length;
    const bit=i=>1n<<BigInt(i);
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(adj[i]&bit(j))check(!(adj[i]&adj[j]),"triangle");
    result.ambient_triangle_checks++;
    check(alpha(n,adj)===m+r+(ok?1:2),"ambient rank");
    result.ambient_exact_rank_checks++;
    const T=Array.from({length:r},(_,i)=>t(i)).concat(Array.from({length:m},(_,h)=>s(h)));
    const tmask=T.reduce((a,i)=>a|bit(i),0n);
    for(let i=0;i<r;i++){
      const priv=[];for(let z=2;z<n;z++)if(!(tmask&bit(z))&&(adj[z]&tmask)===bit(t(i)))priv.push(z);
      check(priv.length===2&&priv.includes(x(i))&&priv.includes(y(i)),"private support");
      result.ambient_private_support_checks++;
    }
    if(exterior){
      const ext=Array.from({length:m},(_,h)=>[p(h),q(h)]).flat(),coreMask=(1n<<BigInt(2+3*r))-1n;
      const supportMask=Array.from({length:m},(_,h)=>s(h)).reduce((a,i)=>a|bit(i),0n);
      for(let M=0;M<(1<<ext.length);M++){
        let J=0n,N=0n,good=true;for(let h=0;h<ext.length;h++)if(M&(1<<h)){const z=ext[h];if(adj[z]&J){good=false;break}J|=bit(z);N|=adj[z]}
        if(!good)continue;
        let B=N&supportMask,U=N&coreMask,b=0,u=0;while(B){B&=B-1n;b++}while(U){U&=U-1n;u++}
        const g=pop(M)-b;
        check(g>=0&&g<=1,"gain");
        if(g===1)check(u>=5,"unexpected tight gain");
        result.exterior_gain_checks++;
      }
    }
  }
  for(let r=3;r<=5;r++){
    const Hs=triples(r),pairs=[];for(let i=0;i<r;i++)for(let j=i+1;j<r;j++)pairs.push([i,j]);
    let feasible=0,maximumSingles=0,maximal=0;
    const total=3**pairs.length;
    for(let code=0;code<total;code++){
      const A=Array(r).fill(0);let c=code;
      for(const [i,j] of pairs){const z=c%3;c=Math.floor(c/3);if(z!==1)A[i]|=1<<j;if(z!==0)A[j]|=1<<i;}
      const d=degreeData(r,A);
      let all=true;
      for(const H of Hs){const a=exactFanRank(r,A,H);check(a===r||a===r+1,"fan rank range");if(a!==r)all=false;result.triple_rank_checks++}
      check(all===d.ok,"degree equivalence");
      result.classification_checks++;result.semicomplete_graphs++;
      if(all){
        feasible++;maximumSingles=Math.max(maximumSingles,d.singles);
        let canThin=false;
        for(const [i,j] of pairs)if((A[i]&(1<<j))&&(A[j]&(1<<i))){
          for(const [p,q] of [[i,j],[j,i]]){A[p]^=1<<q;const valid=Hs.every(H=>exactFanRank(r,A,H)===r);result.maximal_thinning_checks++;A[p]^=1<<q;if(valid)canThin=true}
        }
        if(!canThin){maximal++;check(d.singles===r||d.singles===r-1,"maximal single count")}
      }
      if(r<=4 || code%2341===0)ambientAudit(r,A,Hs,all,r<=4&&code%13===0);
    }
    check(maximumSingles===r,"cycle optimum");
    result.by_r[r]={orientations:total,feasible,maximumSingles,maximal};
  }
  result.passed=true;
  return result;
}
console.log(JSON.stringify(audit(), null, 2));
