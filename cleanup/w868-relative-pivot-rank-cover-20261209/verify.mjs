// Independent direct enumeration of GF(2) kernels, not column elimination.
const pop=m=>{let n=0;for(;m;m&=m-1)n++;return n};
let matrices=0,protectedCases=0,localCases=0,strict=0,rankCoverChecks=0,submodChecks=0;
for(let code=0;code<4096;code++){
 const c=Array.from({length:4},(_,i)=>(code>>(3*i))&7);
 const ker=Array.from({length:16},(_,m)=>m).filter(m=>c.reduce((a,x,i)=>a^((m&(1<<i))?x:0),0)===0);
 const nulls=Array.from({length:16},(_,m)=>Math.log2(ker.filter(x=>(x&~m)===0).length));
 matrices++;
 for(let H=0;H<16;H++){
  protectedCases++;let B=H,P=0;
  for(let i=0;i<4;i++)if(!(H&(1<<i))){let t=B|(1<<i);if(nulls[t]===nulls[B])B=t;else P|=1<<i;}
  const h=nulls[15]-nulls[H];if(pop(P)!==h||nulls[15^P]!==nulls[H])throw Error("pivot");
  for(let A=0;A<16;A++){localCases++;let d=nulls[A]-nulls[A&H],b=pop(A&P);if(d>b)throw Error("local");if(d<b)strict++;}
  const U=15^H, groups=[U&7,U&14,U&9];
  const D=Array.from({length:8},(_,m)=>groups.reduce((a,x,i)=>a|((m&(1<<i))?x:0),0));
  const rank=D.map(x=>nulls[15]-nulls[15^x]);
  for(let a=0;a<8;a++){rankCoverChecks++;if((rank[a]===h)!==(nulls[15^D[a]]===nulls[H]))throw Error("cover");for(let b=0;b<8;b++){submodChecks++;if(rank[a]+rank[b]<rank[a|b]+rank[a&b])throw Error("submodular");}}
 }
}
console.log(JSON.stringify({matrices,protectedCases,localCases,strict,rankCoverChecks,submodChecks}));
