"use strict";
// Reoptimize the remaining positive-three rows. Every candidate is validated
// by the exact original dyadic budget, full local charges and successor rule.
function retunePositive(s,w,math,check,cover,required=0){
  if(s.c!==1||w.terminal||w.children.length<=required)return null;
  const b=BigInt(s.b),twice=2n*math.K(s),D=BigInt(s.D), M=1n<<112n;
  const values=[3,...s.X],ceil=(a,d)=>(a+d-1n)/d;
  for(let k=required;k<w.children.length;k++){
    const z=BigInt(w.children[k].b),e=[7,13,17,19,31,61,89,107,127].find(p=>(1n<<BigInt(p))-1n>=z);
    // No finite price assignment can satisfy the budget if even the bare
    // reciprocal and exponent charges consume the full remaining allowance.
    const H0=[1024n,4n*(b+1n),ceil(128n*BigInt(values.length+1)*twice,twice-D)].reduce((x,y)=>x>y?x:y);
    for(const boost of [1n,4n,16n,256n,4096n]){
      const H=H0*boost, floor=ceil(2n*M,H-1n), group=new Map();
      if(!math.seedOK(s,H>z-1n?H:z-1n))break;
      for(const a of math.primeRows(s,H)){
        if(a.q<z||!a.j&&!a.indices.length)continue;
        const u=a.indices.map(i=>i+1);if(a.j)u.unshift(0);
        const key=u.join(',');if(!group.has(key))group.set(key,{q:a.q,u});
      }
      const S=1n<<44n,den=z-1n;
      const items=[...group.values()];
      const samples=items.map(t=>({q:1+Number(t.q-1n)/Number(den),indices:t.u}));
      const proposal=cover({X:values},1,1+Number(H-1n)/Number(den),samples,Number(S));
      if(!proposal)continue;
      const prices=proposal.slice(1).map(n=>{
        if(!Number.isSafeInteger(n))return floor;
        const q=BigInt(n)*M/(S*den);return q>floor?q:floor;
      });
      for(const t of items){
        const aim=ceil(2n*M,t.q-1n),paid=t.u.reduce((a,i)=>a+prices[i],0n);
        if(paid<aim){const i=t.u.reduce((a,i)=>prices[a]>prices[i]?a:i);prices[i]+=aim-paid}
      }
      if(!math.budget(s,twice,M,z,H,e,prices))continue;
      const candidate={z:String(z),H:String(H),e,scale:String(M),rate:String(prices[0]),
        costs:prices.slice(1).map(String),children:w.children.slice(0,k)};
      if(!check(s,candidate))throw Error('Numerically invalid positive row at '+JSON.stringify(s));
      return candidate;
    }
  }
  return null;
}
function assemble(rows,roots,zeroCounts,changed){
 const zero=new Map(roots.map((r,i)=>[r.preorder,[i,zeroCounts[i]]])),positive=new Map(rows.map(r=>[r.i,r]));
 const stack=[0],ids=[],boundary=[],stats={positive:0,zero:0,terminal_positive:0,new_rows:0,active_zero_roots:0,used_changes:0};
 while(stack.length){
   const i=stack.pop(),z=zero.get(i);if(z){stats.zero+=z[1];stats.active_zero_roots++;boundary.push(z[0]);continue}
   const old=positive.get(i);if(!old)throw Error('Missing subtree');
   stats.positive++;ids.push(i);
   const change=changed.get(i);if(change)stats.used_changes++;
   const w=change??old.old;if(w.terminal)stats.terminal_positive++;
   for(let j=w.children.length-1;j>=0;j--)stack.push(old.childPre[j]);
 }
 stats.new_rows=stats.positive+stats.zero;return {stats,positive_preorder:ids,active_zero_roots:boundary};
}
module.exports={retunePositive,assemble};