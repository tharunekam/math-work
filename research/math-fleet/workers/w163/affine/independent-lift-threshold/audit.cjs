// Exact rank audit. Node.js, no dependencies.
const assert = (x,msg)=>{if(!x)throw Error(msg)};
const xor=(a,b)=>a^b;
function comb(a,k){if(k===0)return [[]];const out=[];for(let i=0;i<=a.length-k;i++)for(const t of comb(a.slice(i+1),k-1))out.push([a[i],...t]);return out;}
function spaces(m,d){
 let S=new Map([["0",[0]]]);for(let j=0;j<d;j++){const next=new Map();for(const s of S.values())for(let v=1;v<(1<<m);v++)if(!s.includes(v)){const t=s.concat(s.map(x=>x^v)).sort((a,b)=>a-b);next.set(t.join(","),t);}S=next;}return [...S.values()];
}
const rank=rows=>{const piv=new Map();for(let x of rows){while(x){const p=x.toString(2).length-1;if(piv.has(p))x^=piv.get(p);else{piv.set(p,x);break;}}}return piv.size};
const q=j=>2**j,L=j=>(q(j)-1)*(q(j)-2)/6,E=j=>q(j)*(q(j)-1)/2,U=j=>q(j)-1-j,D=j=>L(j)-U(j),K=j=>E(j)-q(j)+1,C=j=>K(j)-U(j);
const dim=s=>Math.log2(s.length);
const line=(a,b,c)=>[a^b,a^c,b^c].sort((x,y)=>x-y).join(",");
const edge=(a,b)=>[a,b].sort((x,y)=>x-y).join(",");
let single=0,pairs=0,parallel=0,nonempty=0,disjoint=0,independent=0;
for(const [m,d] of [[2,2],[3,2],[3,3],[4,2],[4,3],[5,3]]){
 const N=2**m,V=Array.from({length:N},(_,i)=>i),edges=new Map(comb(V,2).map((p,i)=>[edge(...p),1n<<BigInt(i)])),lines=new Map(spaces(m,2).map((s,i)=>[s.slice(1).join(","),1n<<BigInt(edges.size+i)]));
 const F=[];
 for(const H of spaces(m,d)){const seen=new Set();for(const s of V){if(seen.has(s))continue;const A=H.map(x=>x^s).sort((a,b)=>a-b);A.forEach(x=>seen.add(x));
  const target=new Map(),r=[],g=[];
  for(const [a,b,c] of comb(A,3)){
    const l=line(a,b,c),t=edges.get(edge(a,b))^edges.get(edge(a,c))^edges.get(edge(b,c));
    r.push(t^lines.get(l)); if(target.has(l))g.push(t^target.get(l));else target.set(l,t);
  }
  assert(rank(g)===C(d),"graph rank");assert(rank(r)===D(d)+K(d),"joint rank");single++;
  F.push({H,A,g,r});
 }}
 let seed=73429;const rand=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;};
 const all=F.length<=160, count=all?F.length*F.length:12000;
 for(let z=0;z<count;z++){
   const a=F[all?Math.floor(z/F.length):rand()%F.length],b=F[all?z%F.length:rand()%F.length];
   const h=dim(a.H.filter(x=>b.H.includes(x))),inter=a.A.filter(x=>b.A.includes(x)),meet=inter.length>0;
   if(meet)assert(dim(inter)===h,"affine intersection");
   assert(rank(a.g.concat(b.g))===2*C(d)-(meet?C(h):0),"pair graph");
   assert(rank(a.r.concat(b.r))===2*(D(d)+K(d))-D(h)-(meet?K(h):0),"pair joint");
   pairs++;if(meet)nonempty++;else{disjoint++;if(h===d)parallel++;if(h<=1)independent++;}
 }
}
const out={single,pairs,parallel,nonempty,disjoint,independent}; 
if(typeof console!=="undefined") console.log(JSON.stringify(out)); else text(out);
