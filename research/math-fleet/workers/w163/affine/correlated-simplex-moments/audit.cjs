'use strict';
function audit(){
  let seed=0x64d581a3>>>0;const rand=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;seed>>>=0;return seed%n};
  const stats={pureVectors:0,pureMembers:0,unionCases:0,unionRows:0,twoSimplexes:0,threeSimplexes:0,fourSimplexes:0,degreeThreeDeficits:0,oneBitCylinderCases:0,oneBitAssignments:0,incidenceFamilies:0,eligibleFamilies:0,componentChecks:0,minimumBudgetSlack:1000};
  const assert=(b,m)=>{if(!b)throw Error(m)};
  const pop=x=>{let n=0;while(x){n++;x&=x-1}return n};
  const span=B=>{let s=[0];for(const b of B)s=s.concat(s.map(x=>x^b));return s};
  const basis=(d,k)=>{let B=[];while(B.length<k){let v=1+rand((1<<d)-1);if(!span(B).includes(v))B.push(v)}return B};
  const wedge=(a,b,d)=>{let p=0,h=0;for(let i=0;i<d;i++)for(let j=i+1;j<d;j++,h++)p|=((((a>>i)&1)*((b>>j)&1))^(((a>>j)&1)*((b>>i)&1)))<<h;return p};
  const dirs=(B,d)=>{let A=[0,...B],out=[];for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++)for(let k=j+1;k<A.length;k++)out.push(wedge(A[i]^A[j],A[i]^A[k],d));return out};
  function pivots(rows){let m=new Map();for(let x of rows){while(x){let j=x.toString(2).length-1;if(m.has(j))x^=m.get(j);else{m.set(j,x);break}}}return m}
  function belongs(x,m){while(x){let j=x.toString(2).length-1;if(!m.has(j))return false;x^=m.get(j)}return true}
  const features=new Map();
  function row(p,d,R){let key=d+":"+R;if(!features.has(key)){let w=d*(d-1)/2,M=[];for(let i=1;i<1<<w;i++)if(pop(i)<=R)M.push(i);features.set(key,{M,F:new Map()})}let {M,F}=features.get(key);if(!F.has(p)){let z=0n;for(let j=0;j<M.length;j++)if((M[j]&p)===M[j])z|=1n<<BigInt(j);F.set(p,z)}return F.get(p)}
  for(let d=2;d<=6;d++){
    const P=dirs(Array.from({length:d},(_,i)=>1<<i),d),S=new Set(P),M=pivots(P.map(p=>row(p,d,2)));
    assert(S.size===P.length&&M.size===P.length,"simplex independent");
    for(let p=1;p<1<<(d*(d-1)/2);p++){let h=belongs(row(p,d,2),M);assert(h===S.has(p),"pure tensor intersection");stats.pureVectors++;if(h)stats.pureMembers++}
  }
  for(let d=3;d<=6;d++)for(let h=2;h<=Math.min(4,d===6?2:4);h++)for(let z=0;z<120;z++){
    const P=[...new Set(Array.from({length:h},()=>dirs(basis(d,2+rand(d-1)),d)).flat())],R=2*h;
    assert(pivots(P.map(p=>row(p,d,R))).size===P.length,"union independent");
    if(h===2&&pivots(P.map(p=>row(p,d,3))).size<P.length)stats.degreeThreeDeficits++;
    stats.unionCases++;stats.unionRows+=P.length;stats[["","","twoSimplexes","threeSimplexes","fourSimplexes"][h]]++;
  }
  for(let a=1;a<=4;a++)for(let b=1;b<=4;b++)for(let oa=0;oa<1<<a;oa++)for(let ob=0;ob<1<<b;ob++){
    let ca=0,cb=0,cab=0;
    for(let q=0;q<1<<(a+b-1);q++){let qa=q&((1<<a)-1),qb=(q&1)|((q>>a)<<1),x=qa^oa,y=qb^ob,A=x===0||x===(1<<a)-1,B=y===0||y===(1<<b)-1;ca+=+A;cb+=+B;cab+=+(A&&B);stats.oneBitAssignments++}
    assert(cab*(1<<(a+b-1))===ca*cb,"one common bit cancels");stats.oneBitCylinderCases++;
  }
  function incidence(F){
    stats.incidenceFamilies++;let h=F.length;
    const allOthers=i=>F.reduce((s,x,j)=>i===j?s:s|x,0);
    if(F.some((x,i)=>pop(x&allOthers(i))<2))return;
    stats.eligibleFamilies++;let unseen=new Set(Array.from({length:h},(_,i)=>i)),total=0;
    while(unseen.size){let first=unseen.values().next().value,comp=[first],mask=F[first];unseen.delete(first);
      for(let changed=true;changed;){changed=false;for(const j of [...unseen])if(F[j]&mask){comp.push(j);mask|=F[j];unseen.delete(j);changed=true}}
      assert(comp.length>=2,"component size");let seen=0,cost=0;
      for(const i of comp){let shared=pop(F[i]&seen);if(seen){assert(shared>=1,"connected ordering");cost+=shared>=2?3:2}seen|=F[i]}
      assert(2*cost>=3*comp.length,"moment component cost");stats.componentChecks++;total+=cost
    }
    assert(2*total>=3*h,"global cost");stats.minimumBudgetSlack=Math.min(stats.minimumBudgetSlack,2*total-3*h)
  }
  for(let i=0;i<4096;i++){incidence([i&15,(i>>4)&15,(i>>8)&15]);incidence([i&7,(i>>3)&7,(i>>6)&7,(i>>9)&7])}
  for(let h=2;h<=12;h++)for(let j=0;j<500;j++)incidence(Array.from({length:h},()=>rand(1<<Math.min(10,h+1))));
  return stats;
}
console.log(JSON.stringify(audit()));
