import { taggedBall } from "./borel-chart-kernel.mjs";
function classLengths(m,cap=27) {
 if(m<4||m%2||16*m**4>=2**52)throw Error("expected even base modulus, exact integer packing required");
 const lengths=[0,...Array(7).fill(null)],multiplicity=[0,...Array(7).fill(null)],samples=[];
 for(let r=1;r<=cap;r++){
  let count=0;taggedBall(r,()=>count++);const words=new Float64Array(count);let idx=0;
  const n=2*m,mod=v=>(v%n+n)%n,enc=(a,b,c,d)=>((a*m+b)*m+c)*m+d;
  taggedBall(r,(a,b,c,d)=>{
   a=mod(a);b=mod(b);c=mod(c);d=mod(d);
   const pos=enc(a%m,b%m,c%m,d%m),neg=enc((n-a)%m,(n-b)%m,(n-c)%m,(n-d)%m);
   if(pos===neg)throw Error("self-negative projective matrix");
   if(neg<pos){a=(n-a)%n;b=(n-b)%n;c=(n-c)%n;d=(n-d)%n;}
   words[idx++]=16*Math.min(pos,neg)+8*Math.floor(a/m)+4*Math.floor(b/m)+2*Math.floor(c/m)+Math.floor(d/m);
  });
  words.sort();const frequency=Array(8).fill(0);let distinct=0,baseCount=0;
  for(let i=0;i<count;){
   let j=i;const base=Math.floor(words[i]/16),nibbles=[];
   while(j<count&&Math.floor(words[j]/16)===base){const high=words[j]%16;nibbles.push(high);distinct++;do{j++;}while(j<count&&words[j]===words[j-1]);}
   baseCount++;
   if(nibbles.length>1){
    let z=base;const d=z%m;z=(z-d)/m;const c=z%m;z=(z-c)/m;const b=z%m,a=(z-b)/m;
    for(let v=1;v<nibbles.length;v++)for(let u=0;u<v;u++){
     const q=nibbles[v]^nibbles[u],aa=q>>3,bb=(q>>2)&1,cc=(q>>1)&1,dd=q&1;
     const xx=(d*aa-b*cc)&1,xy=(d*bb-b*dd)&1,yx=(a*cc-c*aa)&1,yy=(a*dd-c*bb)&1;
     if(xx!==yy)throw Error("nontraceless relative code");frequency[4*xx+2*xy+yx]++;
    }
   }i=j;
  }
  let found=false;for(let c=1;c<8;c++)if(lengths[c]===null&&frequency[c]){lengths[c]=2*r;multiplicity[c]=frequency[c];found=true;}
  if(found)samples.push({r,integral:count,upstairs:distinct,downstairs:baseCount,kernelPairFrequencies:frequency});
  if(!lengths.includes(null))break;
 }
 if(lengths.includes(null))throw Error("radius not sufficient: "+m);
 const B=lengths[5],C=lengths[3],A=lengths[6];
 if(B!==C||![B,B+2].includes(A))throw Error("invertible orbit");
 const e=Math.min(lengths[1],lengths[2],lengths[7]);
 if(e<m&&(lengths[1]!==e||lengths[7]!==e||![e,e+2].includes(lengths[2])))throw Error("nilpotent orbit");
 return {base:m,level:2*m,lengths,multiplicity,samples};
}
function signedBaseCheck(m) {
 const n=2*m,enc=(a,b,c,d)=>((a*n+b)*n+c)*n+d;
 const id=enc(1,0,0,1),seen=new Map([[id,[0,-1,-1]]]),q=[id],targets=[];
 for(let k=0;k<8;k++){const u=k>>2,v=(k>>1)&1,w=k&1,a=1+m*u,b=m*v,c=m*w;
   targets.push(enc(a,b,c,a),enc((n-a)%n,(n-b)%n,(n-c)%n,(n-a)%n));}
 for(let i=0; i<q.length; i++){
  const key=q[i],cur=seen.get(key),d=key%n;let z=(key-d)/n;const c=z%n;z=(z-c)/n;const b=z%n,a=(z-b)/n;
  for(const [g,nb] of [enc(a,(b+a)%n,c,(d+c)%n),enc(a,(b-a+n)%n,c,(d-c+n)%n),
    enc(b,(n-a)%n,d,(n-c)%n),enc((n-b)%n,a,(n-d)%n,c)].entries()){
    if(!seen.has(nb)){seen.set(nb,[cur[0]+1,i,g]);q.push(nb);}
  }
 }
 const words=targets.map(k=>{const a=[];let z=seen.get(k);while(z[1]>=0){a.push("tTrR"[z[2]]);z=seen.get(q[z[1]]);}return a.reverse().join("");});
 const signed=words.map(w=>w.length);return {base:m,level:n,order:seen.size,signed,words};
}
const bases=process.argv.length>2?process.argv.slice(2).map(Number):[...Array.from({length:63},(_,i)=>4+2*i),256,512,1024,338,1970];
const rows=bases.map(m=>classLengths(m,29));
const signed=bases.filter(m=>m<=32).map(signedBaseCheck);
for(const s of signed){const r=rows.find(v=>v.base===s.base);if(r.lengths.some((v,i)=>v!==s.signed[2*i]))throw Error("physical signed BFS disagrees");}
console.log(JSON.stringify({rows,signed}));
