const experiment = function experiment(){
const norm=([x,y])=>x*x+y*y, add=([x,y],[u,v])=>[x+u,y+v], mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u], zero=[0n,0n], key=z=>z.join(","), mod=(x,p)=>(x%p+p)%p;
const gcd=(a,b)=>b?gcd(b,a%b):a;
function prime(p){if(p<2)return false;for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true}
function gp(p){for(let a=1;a*a<p;a++){let b=Math.floor(Math.sqrt(p-a*a));if(a*a+b*b===p)return [BigInt(a),BigInt(b)]}throw Error("not split")}
function primes(start,k){let a=[];for(let p=start;a.length<k;p++)if(p%4===1&&prime(p))a.push(p);return a}
function product(x){return x.reduce(mul,[1n,0n])}
function cart(lists){let v=[zero];for(const a of lists)v=v.flatMap(x=>a.map(y=>add(x,y)));return v}
let rng=1234567;function rand(n){rng=(Math.imul(rng,1664525)+1013904223)>>>0;return rng%n}
function calc(blocks,cs,detail=false){
 const ps=blocks.flat(), gs=ps.map(gp), G=product(gs), q=norm(G), h=gs.map((g,i)=>mul(cs[i],product(gs.filter((_,j)=>i!==j))));
 let offset=0;const groups=blocks.map(b=>{let a=h.slice(offset,offset+b.length);offset+=b.length;return a});
 const locals=groups.map(g=>g.flatMap((x,i)=>g.slice(i).map(y=>add(x,y))));
 const profiles=cart(locals), K=new Set(profiles.map(z=>norm(z).toString())).size;
 let A=cart(groups), X=A.reduce((x,z)=>norm(z)>x?norm(z):x,0n);
 if(!detail)return {K,X};
 const n=A.length, ak=new Set(A.map(key));if(ak.size!==n||A.some(([x,y])=>ak.has(key([-x,-y]))))throw Error("colors");
 if(new Set(profiles.map(key)).size!==profiles.length)throw Error("profile vector count");
 // Opposite quotient: i = a/b mod p for chosen g=a+bi, so conjugate a-bi vanishes.
 const residue=(z,i)=>{const p=BigInt(ps[i]), [a,b]=gs[i];return mod(z[0]*b+z[1]*a,p)};
 const masses=[];let base=0, totalBad=0n, V=BigInt(profiles.length), allClean=0, dirtyByPrime=Array(ps.length).fill(0);
 for(let j=0;j<blocks.length;j++){let k=blocks[j].length;for(let i=base;i<base+k;i++){
 let hist=new Map();for(const x of groups[j]){let s=residue(x,i).toString();hist.set(s,(hist.get(s)||0)+1)}
 if(hist.has("0"))throw Error("nonzero opposite residues");
 const m=Math.max(...hist.values()), localV=BigInt(locals[j].length);
 totalBad+=BigInt(m)*(V/localV);masses.push({p:ps[i],m,block:j});
 }base+=k}
 // Complete label computation with all profiles and all ordered pairs, separately.
 const seen=new Set(), cleanLabels=new Set();
 for(const z of profiles){let L=norm(z), good=true;for(let i=0;i<ps.length;i++){
 const p=BigInt(ps[i]), [a,b]=gs[i]; const omitted=mod(z[0]*b-z[1]*a,p)!==0n; 
 if(omitted&&L%p===0n){if(residue(z,i)!==0n)throw Error("orientation");good=false;dirtyByPrime[i]++}
 if(!omitted&&L%p!==0n)throw Error("coverage");
 }if(good){allClean++;cleanLabels.add(L.toString())}}
 let g=0n;
 for(const x of A)for(const y of A){let L=norm(add(x,y));seen.add(L.toString());g=gcd(g,L)}
 if(seen.size!==K||cleanLabels.size!==allClean||V-BigInt(allClean)>totalBad)throw Error("bound");
 for(let i=0;i<ps.length;i++){let {m,block}=masses[i];if(BigInt(dirtyByPrime[i])>BigInt(m)*(V/BigInt(locals[block].length)))throw Error("prime bound")}
 return {n,K,X,q,V,allClean,totalBad,guaranteed:V>totalBad?V-totalBad:0n,gcd:g,orderedPairs:n*n,masses,dirtyByPrime,points:A,coeffs:cs};
}
let results=[];
for(let [starts,ks,trials] of [[[101,307],[12,12],40],[[101,307,907],[8,8,8],16],[[41,173,401,1009],[4,4,4,4],36]]){
 const blocks=starts.map((s,i)=>primes(s,ks[i]));let ps=blocks.flat(), base=ps.map((_,i)=>i===0?[2n,0n]:[1n,0n]);
 let initial=calc(blocks,base,true), best=initial, tested=0, cap=initial.X;
 for(let t=0;t<trials;t++){
 let cs=ps.map((_,i)=>i===0?[2n,0n]:[[1n,0n],[-1n,0n],[0n,1n],[0n,-1n],[1n,1n],[-1n,1n],[1n,-1n],[-1n,-1n]][rand(8)]);
 let o=calc(blocks,cs);tested++;
 if(o.X<=cap&&o.K<=best.K){let d=calc(blocks,cs,true);if(d.gcd===1n&&(d.K<best.K||d.allClean<best.allClean))best=d}
 }
 results.push({blocks,tested,initial,best})
}
return results};
console.log(JSON.stringify(experiment(),(_,v)=>typeof v==='bigint'?v.toString():v,2));
