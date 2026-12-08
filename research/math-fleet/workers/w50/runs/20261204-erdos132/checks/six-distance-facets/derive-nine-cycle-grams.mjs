// Construct exact integer mixed-Gram identities from the six raw equality words.
// Gaussian elimination uses BigInt and exact division by content at every step.
function gramProof(word,degree=3) {
  const prv=word.split("").map(Number),n=(1+Math.sqrt(1+8*word.length))/2,k=Math.max(...prv)+1,primes=[2,3,5,7,11].slice(0,k);
  function add(p,q,sg=1){let a=new Map(p);for(const [k,v] of q){const h=(a.get(k)||0)+sg*v;if(h)a.set(k,h);else a.delete(k);}return a;}
  function mul(p,q){let a=new Map();for(let [i,u] of p)for(let [j,v] of q){const h=(a.get(i*j)||0)+u*v;if(h)a.set(i*j,h);else a.delete(i*j);}return a;}
  const one=new Map([[1,1]]);
  const x=primes.map(p=>new Map([[p,1]]));
  function ds(i,j){if(i===j)return new Map();if(i>j)[i,j]=[j,i];return x[prv[i*(2*n-1-i)/2+j-i-1]];}
  function entry(o,i,j){return add(add(ds(o,i),ds(o,j)),ds(i,j),-1);}
  function minor(o,rs,cs){const a=rs.map(i=>cs.map(j=>entry(o,i,j)));const det=(i,j,k,l)=>add(mul(a[1][i],a[2][j]),mul(a[1][k],a[2][l]),-1);return add(add(mul(a[0][0],det(1,2,2,1)),mul(a[0][1],det(0,2,2,0)),-1),mul(a[0][2],det(0,1,1,0)));}
  function combos(arr,k){if(k===0)return [[]];return arr.flatMap((x,i)=>combos(arr.slice(i+1),k-1).map(t=>[x,...t]));}
  function multiset(arr,k){if(k===0)return [[]];return arr.flatMap((x,i)=>multiset(arr.slice(i),k-1).map(t=>[x,...t]));}
  const monos=multiset(primes,degree).map(t=>t.reduce((a,b)=>a*b,1)).sort((a,b)=>a-b);
  const shifts=multiset(primes,degree-3).map(t=>t.reduce((a,b)=>a*b,1));
  const gs=[];for(let o=0;o<1;o++){const triples=combos(Array.from({length:n},(_,i)=>i).filter(v=>o!==v),3);
    for(let i=0;i<triples.length;i++)for(let j=i;j<triples.length;j++){const a=triples[i],b=triples[j],p=minor(o,a,b);
      const pack=[o,...a,...b].reduceRight((a,b)=>a*16+b,0);
      for(const shift of shifts)gs.push({pack,shift,p:mul(p,new Map([[shift,1]]))});}}
  const gcd=(a,b)=>{if(a<0n)a=-a;if(b<0n)b=-b;while(b!==0n)[a,b]=[b,a%b];return a;};
  const basis=new Map(),nt=gs.length+1,nm=monos.length,last=nm+gs.length;
  function vec(p,j){const row=[...monos.map(m=>BigInt(p.get(m)||0)),...Array(nt).fill(0n)];row[nm+j]=1n;return row;}
  function cancel(row,pivot,base){const r=row[pivot],l=base[pivot],d=gcd(l,r),a=l/d,b=r/d;
    let g=0n;for(let j=pivot;j<row.length;j++){row[j]=a*row[j]-b*base[j];if(g!==1n)g=gcd(g,row[j]);}
    if(g>1n)for(let j=pivot;j<row.length;j++)row[j]/=g;
  }
  function reduce(row,make){for(let j=0;j<nm;j++){if(row[j]===0n)continue;if(basis.has(j))cancel(row,j,basis.get(j));else{if(make)basis.set(j,row);return false;}}return true;}
  for(let j=0;j<gs.length;j++)reduce(vec(gs[j].p,j),true);
  const facs=[];for(let i=0;i<k;i++)facs.push({ij:[i,0],p:x[i]});for(let i=0;i<k;i++)for(let j=0;j<i;j++)facs.push({ij:[i,j+1],p:add(x[i],x[j],-1)});
  let best=null;
  for(const fs of multiset(facs,degree)){const poly=fs.reduce((p,a)=>mul(p,a.p),one);const v=vec(poly,gs.length);if(!reduce(v,false))continue;
    if(v[last]<0n)for(let j=nm;j<v.length;j++)v[j]=-v[j];
    const terms=[];for(let i=0;i<gs.length;i++)if(v[nm+i])terms.push([gs[i].pack,gs[i].shift,(-v[nm+i]).toString()]);
    const score=terms.length*1000+terms.reduce((s,r)=>s+r[2].length,0);
    if(!best||score<best.score)best={score,word,degree,rank:basis.size,scale:v[last].toString(),factors:fs.map(z=>z.ij),terms};
  }
  return best;
}
const words=["001121023401330","001121033304404","001120231323240","001121033304414","0011023342","0011012230"];
const proofs=words.map(w=>gramProof(w));
if(proofs.some(p=>!p))throw Error("Missing identity");
console.log(JSON.stringify(proofs,null,2));
