// Test the branching-profile consequence on cyclic groups (including nonsplit
// cyclic extensions). For each subset S this checks the hypotheses independently.
function check(ms,S) {
 const size=ms.reduce((a,b)=>a*b,1);
 // H_j has size prod_{i<=j} m_i, so moduli of the flag tree decrease.
 const mod=[size];for(const m of ms)mod.push(mod.at(-1)/m);
 const occ=new Set(S);
 const rep=ms.map((m,i)=>{
   const kids=new Map;for(const x of S){const v=x%mod[i+1];if(!kids.has(v))kids.set(v,new Set);
      kids.get(v).add(x%mod[i]);}return [...kids.values()].some(z=>z.size===m);
 });
 if(rep.includes(false))return null;
 const D=new Set;for(const a of occ)for(const b of occ)D.add((a-b+size)%size);
 function profile(level,r) {
   if(level===0)return D.has(r)?new Set(['']):new Set;
   const count=new Map;
   for(let j=0;j<ms[level-1];j++)for(const lower of profile(level-1,r+mod[level]*j))
     count.set(lower,1+(count.get(lower)||0));
   const up=new Set;for(const [lower,v] of count)for(let j=0;j<v;j++)up.add(lower+j+',');
   return up;
 }
 const P=profile(ms.length,0);
 if(P.size!==D.size)throw Error("compression cardinality");
 function sub(v,nonzero){if(v.length===ms.length){
    if(!P.has(v.join(',')+','))throw Error("rectangle loss");return;}
    for(let j=0;j<ms[v.length];j++)if(j===0||nonzero<2)sub([...v,j],nonzero+Number(j>0));}
 sub([],0);
 const target=1+ms.reduce((a,b)=>a+b-1,0)+ms.reduce((a,b,i)=>a+(b-1)*ms.slice(i+1).reduce((c,d)=>c+d-1,0),0);
 if(D.size<target)throw Error("sharp bound");
 return D.size;
}
function exhaustive(ms){const N=ms.reduce((a,b)=>a*b,1);let good=0,least=N+1;
 for(let v=0;v<2**N;v++){const S=[];for(let i=0;i<N;i++)if((v>>i)&1)S.push(i);
  const d=check(ms,S);if(d!==null){good++;least=Math.min(least,d);}}
 return {flag:ms,mode:"all cyclic subsets",tested:2**N,eligible:good,minDifferenceSize:least};}
let seed=20261207;
function rand(n){seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed%n;}
function planted(ms,tries){const N=ms.reduce((a,b)=>a*b,1),m=[N];for(const k of ms)m.push(m.at(-1)/k);
 let least=N+1;
 for(let t=0;t<tries;t++){const S=new Set();for(let i=0;i<ms.length;i++){const base=rand(m[i+1]);
    for(let j=0;j<ms[i];j++)S.add(base+j*m[i+1]+rand(N/m[i])*m[i]);}
    const d=check(ms,[...S]);if(d===null)throw Error("missing planted flag");least=Math.min(least,d);}
 return {flag:ms,mode:"planted cyclic full-branch flags",tested:tries,eligible:tries,minDifferenceSize:least};}
const result={scope:"Verifies cardinality-preserving downward profiles and all pair rectangles; abstains if original cyclic flag witnesses absent.",tables:[
exhaustive([3]),exhaustive([3,3]),exhaustive([3,5]),exhaustive([5,3]),planted([3,3,3],2500),planted([3,5,3],2500),planted([3,3,3,3],1000),
planted([9,3,5],1000)]};
console.log(JSON.stringify(result,null,2));