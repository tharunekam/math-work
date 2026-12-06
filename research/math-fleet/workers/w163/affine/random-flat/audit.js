'use strict';
function audit(){
 const assert=(v,m)=>{if(!v)throw Error(m)};
 const dim=n=>Math.log2(n);
 const rankD=d=>((2**d-1)*(2**d-2))/6-2**d+1+d;
 const rankG=d=>((2**d-1)*(2**d-2))/2;
 const choose2=(n,k)=>{let a=1n,b=1n;for(let i=0;i<k;i++){a*=2n**BigInt(n-i)-1n;b*=2n**BigInt(k-i)-1n;}return a/b;};
 const key=a=>a.join(',');
 const subspaces=m=>{
  let s=[[0]],level=s;
  for(let d=1;d<=m;d++){
   let next=new Map();
   for(const H of level)for(let x=1;x<2**m;x++)if(!H.includes(x)){
    let K=H.concat(H.map(y=>x^y)).sort((a,b)=>a-b);next.set(key(K),K);
   }
   level=Array.from(next.values());assert(BigInt(level.length)===choose2(m,d),'Gaussian count');s=s.concat(level);
  }
  return s;
 };
 const lineKey=(a,b)=>key([a,b,a^b].sort((x,y)=>x-y));
 const combos=(a,k,fn)=>{let x=[];function go(i){if(x.length===k){fn(...x);return;}for(let j=i;j<=a.length-k+x.length;j++){x.push(a[j]);go(j+1);x.pop();}}go(0);};
 const basis=rows=>{const B=new Map();for(let x of rows){while(x){let p=x.toString(2).length-1;if(B.has(p))x^=B.get(p);else {B.set(p,x);break;}}}return Array.from(B.values());};
 const intersections=(a,b)=>a.filter(x=>b.includes(x));
 let flatPairs=0,flatRanks=0,cosetPairs=0,cosetRanks=0,nontrivialJoint=0,oldCases=0,affineSystems=0,nonCocycleOlds=0,overlapHistogram={};
 for(let m=1;m<=5;m++){
  let S=subspaces(m),N=2**m;
  let lines=new Map();for(const H of S)if(H.length===4)lines.set(key(H.slice(1)),lines.size);
  const L=(a,b,c)=>1n<<BigInt(lines.get(lineKey(a^b,a^c)));
  const rows=H=>{let out=[];combos(H.slice(1),3,(a,b,c)=>out.push(L(0,a,b)^L(0,a,c)^L(0,b,c)^L(a,b,c)));return out;};
  let bases=S.map(H=>basis(rows(H)));
  for(let i=0;i<S.length;i++){assert(bases[i].length===rankD(dim(S[i].length)),'flat rank');flatRanks++;}
  for(let i=0;i<S.length;i++)for(let j=0;j<=i;j++){
   let d=dim(S[i].length),e=dim(S[j].length),h=dim(intersections(S[i],S[j]).length);
   assert(basis(bases[i].concat(bases[j])).length===rankD(d)+rankD(e)-rankD(h),'flat joint rank');
   flatPairs++;
  }
  if(m>4)continue;
  let edges=new Map();for(let a=0;a<N;a++)for(let b=a+1;b<N;b++)edges.set(key([a,b]),edges.size);
  const E=(a,b)=>1n<<BigInt(edges.get(key(a<b?[a,b]:[b,a])));
  const edgeRows=C=>{let out=[];combos(C,3,(a,b,c)=>out.push(E(a,b)^E(a,c)^E(b,c)));return out;};
  const items=[];
  for(let i=0;i<S.length;i++){
   let H=S[i],seen=new Set();
   for(let x=0;x<N;x++)if(!seen.has(x)){
    let C=H.map(y=>x^y).sort((a,b)=>a-b);C.forEach(y=>seen.add(y));
    let B=basis(edgeRows(C));assert(B.length===rankG(dim(H.length)),'coset rank');
    cosetRanks++;items.push({i,C,B});
   }
  }
  for(let i=0;i<items.length;i++)for(let j=0;j<=i;j++){
   let {C,B}=items[i],{C:D,B:Q}=items[j],n=intersections(C,D).length,h=n?dim(n):0;
   assert(basis(B.concat(Q)).length===rankG(dim(C.length))+rankG(dim(D.length))-rankG(h),'coset joint rank');
   cosetPairs++;if(rankG(h)>0)nontrivialJoint++;
   let k=String(n);overlapHistogram[k]=(overlapHistogram[k]||0)+1;
  }
  // Test affine consistency against arbitrary old line assignments; not only global coboundaries.
  let seed=0x12345678+m;const rand=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed>>>31;};
  const rhsBit=1n<<BigInt(edges.size);
  for(let trial=0;trial<24;trial++){
   let t=0n;for(let i=0;i<lines.size;i++)if(rand())t|=1n<<BigInt(i);
   const parity=x=>{let v=0;while(x){v^=1;x&=x-1n;}return v;};
   let ok=S.map((H,i)=>bases[i].every(row=>!parity(row&t)));
   if(!ok[ok.length-1])nonCocycleOlds++;
   let candidates=items.filter(x=>ok[x.i]);oldCases++;
   let augmented=candidates.map(({C})=>{let out=[];combos(C,3,(a,b,c)=>out.push(E(a,b)^E(a,c)^E(b,c)^(t&L(a,b,c)?rhsBit:0n)));return out;});
   for(let q=0;q<Math.min(256,candidates.length*candidates.length);q++){
    let i=(q*97+trial)%candidates.length,j=(q*53+trial*7)%candidates.length;
    let A=candidates[i],B=candidates[j],n=intersections(A.C,B.C).length,h=n?dim(n):0;
    let expected=rankG(dim(A.C.length))+rankG(dim(B.C.length))-rankG(h);
    assert(basis(augmented[i].concat(augmented[j])).length===expected,'joint affine consistency');
    affineSystems++;
   }
  }
 }
 for(let d=0;d<=20;d++)assert(rankD(d+1)-rankD(d)===rankG(d),'rank recurrence');
 return {flatRanks,flatPairs,cosetRanks,cosetPairs,nontrivialJoint,oldCases,affineSystems,nonCocycleOlds,overlapHistogram};
}
console.log(JSON.stringify(audit(),null,2));
