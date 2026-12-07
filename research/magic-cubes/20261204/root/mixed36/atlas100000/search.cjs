function gcdNumber(a,b) { while (b) [a,b]=[b,a%b]; return a; }
function gcdBig(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a;}
function rootFloor(n,k){
  if(n<0n)throw Error("negative radicand");if(n<2n)return n;
  let x=1n<<BigInt(Math.ceil(n.toString(2).length/k)),K=BigInt(k);
  while(true){let y=((K-1n)*x+n/x**(K-1n))/K;if(y>=x)return x;x=y;}
}
function primeList(max){
 const flags=new Uint8Array(max+1),pr=[];for(let n=2;n<=max;n++)if(!flags[n]){pr.push(n);for(let k=n*n;k<=max;k+=n)flags[k]=1;}return pr;}
// All coordinates are cube roots. The packed sort keys are exact nonnegative integers.
function gapEdges(H,p,begin,end){
  const radix=2**Math.ceil(Math.log2(H+1));
  if(!Number.isSafeInteger(Math.floor((H**3-1)/p)*radix+H))throw Error("unsafe key width");
  const cube=Array.from({length:H+1},(_,a)=>a**3);
  const residues=Array.from({length:p},(_,a)=>a**3%p);
  const reverse=new Int32Array(p).fill(-1);
  residues.forEach((r,i)=>{if(reverse[r]!==-1)throw Error("cube map is not bijective");reverse[r]=i;});
  const tally={pairs:0,distinctGaps:0,multiplicity3:0,maxMultiplicity:0,distinctStrips:0};
  const edges=[],logs=[];
  for(let k=begin;k<end;k++){
    const buf=[];
    for(let a=1;a<H;a++){
      let b0=reverse[(residues[a%p]+k)%p];
      let b=b0+p*(1+Math.floor((a-b0)/p));
      for(;b<=H;b+=p)buf.push(((cube[b]-cube[a]-k)/p)*radix+a);
    }
    const v=Float64Array.from(buf).sort();tally.pairs+=v.length;let count=0;
    for(let i=0,j;i<v.length;i=j){
      const gapClass=Math.floor(v[i]/radix);
      for(j=i+1;j<v.length&&Math.floor(v[j]/radix)===gapClass;j++){}
      const n=j-i;tally.distinctGaps++;tally.maxMultiplicity=Math.max(n,tally.maxMultiplicity);
      if(n<3)continue;tally.multiplicity3++;
      const reps=[],gap=p*gapClass+k;
      for(let t=i;t<j;t++){
        const a=v[t]-gapClass*radix,r=cube[a]+gap,b=Math.round(Math.cbrt(r));
        if(!Number.isInteger(a)||!(a<b&&b<=H)||cube[b]!==r)throw Error("packed-pair mismatch");
        reps.push([a,b]);
      }
      for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){
        const u=[reps[a][0],reps[b][0],reps[c][0]],w=[reps[a][1],reps[b][1],reps[c][1]];
        if(new Set([...u,...w]).size!==6)continue;
        edges.push([...u,...w]);count++;tally.distinctStrips++;
      }
    }
    logs.push([k,v.length,count]);
  }
  return {H,p,begin,end,tally,edges,logs};
}
function joins(edges){
  const adj=new Map(),cols=[];
  const key=v=>v.join(",");
  for(const e of edges){
    const v=e.slice(0,3),w=e.slice(3),a=key(v),b=key(w);
    if(!adj.has(a))adj.set(a,[]);if(!adj.has(b))adj.set(b,[]);
    adj.get(a).push(w);adj.get(b).push(v);
  }
  let wedges=0,maxDegree=0;
  for(const [a,neighbours] of adj){
    maxDegree=Math.max(maxDegree,neighbours.length);
    const v=a.split(",").map(Number);
    for(let i=0;i<neighbours.length;i++)for(let j=i+1;j<neighbours.length;j++){
      wedges++;
      const ws=[v,neighbours[i],neighbours[j]].sort((a,b)=>a[0]-b[0]);
      if(new Set(ws.flat()).size!==9)continue;
      for(const col of ws){if(col[1]**3-col[0]**3!==v[1]**3-v[0]**3||col[2]**3-col[0]**3!==v[2]**3-v[0]**3)throw Error("invalid wedge");}
      cols.push(ws);
    }
  }
  return {edges:edges.length,vertices:adj.size,maxDegree,wedges,witnesses:cols};
}
function rationalCompletions(edges,maxQ,normalize){
 const ps=primeList(175000),factorCache=new Map();
 function factor(n){
  if(factorCache.has(n))return factorCache.get(n);
  let v=n,out=[];
  for(const p of ps){if(p*p>v)break;if(v%p)continue;let e=0;do{v/=p;e++;}while(v%p===0);out.push([p,e]);}
  if(v>1)out.push([v,1]);factorCache.set(n,out);return out;
 }
 const cubes=Array.from({length:maxQ+1},(_,q)=>BigInt(q)**3n),sq=Array.from({length:64},(_,i)=>Array.from({length:64},(_,j)=>j*j%64).includes(i));
 const summary={raw_input:edges.length,primitive_normalization:normalize,max_q:maxQ,strips:0,strip_denominators:0,divisors:0,positive_pairs:0,old_columns:0,nonold_positive:[],missing_old:0};
 const done=new Set();
 for(const edge of edges){
  let s=edge;if(normalize){const g=s.reduce(gcdNumber);s=s.map(v=>v/g);const id=s.join(",");if(done.has(id))continue;done.add(id);}
  const [a,b,c,d,e,f]=s,D=b**3-a**3,E=c**3-a**3;
  if(e**3-d**3!==D||f**3-d**3!==E)throw Error("non-strip");
  const ds=[...factor(b-a),...factor(b*b+a*b+a*a)];
  summary.strips++;
  for(let q=1;q<=maxQ;q++){
   summary.strip_denominators++;
   const fac=new Map();
   for(const [p,n] of ds)fac.set(p,(fac.get(p)||0)+n);
   for(const [p,n] of factor(q))fac.set(p,(fac.get(p)||0)+3*n);
   const G=BigInt(D)*cubes[q],F=BigInt(E)*cubes[q],cap=Number(rootFloor(G-1n,3));
   const hs=[1];
   for(const [p,n] of fac){
    const count=hs.length;
    for(let j=0;j<count;j++){let v=hs[j];for(let l=0;l<n;l++){v*=p;if(v>cap)break;hs.push(v);}}
   }
   let old=0;
   for(const h of hs){
    if(h>cap)continue;summary.divisors++;
    const H=BigInt(h),v=4n*(G/H)-H*H;
    if(v%3n)continue;const t=v/3n;
    if(!sq[Number(t%64n)])continue;
    const r=rootFloor(t,2);if(r*r!==t||r<=H||(r-H)%2n)continue;
    const x=(r-H)/2n,y=x+H;summary.positive_pairs++;
    if(y**3n-x**3n!==G)throw Error("first gap");
    const zc=x**3n+F,z=rootFloor(zc,3);if(z**3n!==zc)continue;
    if((x===BigInt(a*q)&&y===BigInt(b*q)&&z===BigInt(c*q))||(x===BigInt(d*q)&&y===BigInt(e*q)&&z===BigInt(f*q))){old++;continue;}
    const u=[x,y,z],Q=BigInt(q),uniq=new Set(s.map(v=>BigInt(v)*Q).concat(u)).size;
    summary.nonold_positive.push({s,q,roots:u.map(String),distinct:uniq,reduced:gcdBig(Q,u.reduce(gcdBig))===1n});
   }
   summary.old_columns+=old;if(old!==2)summary.missing_old++;
  }
 }
 return summary;
}
const fs = require('node:fs');
const [mode,input,limit,output] = process.argv.slice(2);
if (mode === 'atlas') {
  const H = Number(input), p = Number(limit), strips = [], log = [];
  for(let start=0;start<p;start+=600){const r=gapEdges(H,p,start,Math.min(start+600,p));strips.push(...r.edges);log.push(r.tally);}
  fs.writeFileSync(output, strips.map(e=>e.join(' ')+'\n').join(''));
  const totals={};for(const r of log)for(const [k,v] of Object.entries(r))totals[k]=k==='maxMultiplicity'?Math.max(totals[k]||0,v):(totals[k]||0)+v;
  if(totals.pairs!==H*(H-1)/2)throw Error('incomplete pair coverage');
  const g=new Set(strips.map(s=>{let d=s.reduce(gcdNumber);return s.map(v=>v/d).join(',');}));
  console.log(JSON.stringify({t:totals,graph:joins(strips),primitives:g.size},null,2));
} else if(mode==='close') {
  const raw=fs.readFileSync(input,'utf8').trim().split(/\n/).map(s=>s.split(/\s+/).map(Number));
  const [pivot, maxQ, normalization] = limit.split(','); const norm = normalization==='primitive';
  const source=norm?[...new Map(raw.map(s=>{const d=s.reduce(gcdNumber),p=s.map(v=>v/d);return [p.join(','),p];})).values()]:raw;
  const rows=pivot==='xz'?source.map(s=>[s[0],s[2],s[1],s[3],s[5],s[4]]):source;
  console.log(JSON.stringify(rationalCompletions(rows,Number(maxQ),norm),null,2));
} else {throw Error('Use atlas H prime strips.txt, or close strips.txt xy|max and choices given in README');}
