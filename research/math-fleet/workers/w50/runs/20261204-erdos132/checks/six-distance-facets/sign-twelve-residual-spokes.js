'use strict';
function rankCase(n,word,degree=3,prime=101){
 const k=5,edge=(i,j)=>{if(i>j)[i,j]=[j,i];return i*(2*n-i-1)/2+j-i-1;};
 const mons=[],indices=Array.from({length:degree+1},()=>new Map()),factor=Array.from({length:5},(_,j)=>8**j);
 function exps(d,lo,id){if(!d){indices[degree].set(id,mons.length);mons.push(id);return;}for(let i=lo;i<k;i++)exps(d-1,i,id+factor[i]);}
 exps(degree,0,0);const dmul=[];function mul(d,lo,ix){if(!d){dmul.push(ix);return;}for(let i=lo;i<k;i++)mul(d-1,i,ix+factor[i]);}mul(degree-3,0,0);
 const inverses=[0,1];for(let i=2;i<prime;i++)inverses[i]=prime-(Math.floor(prime/i)*inverses[prime%i])%prime;
 const basis=new Array(mons.length),pivs=[],witness=[],tri=[];
 function add(d){let v=Int32Array.from(d);for(let i=0;i<v.length;i++){let x=v[i]%prime;if(x<0)x+=prime;if(!x)continue;const b=basis[i];if(!b){const u=inverses[x];for(let j=i;j<v.length;j++){v[j]=((v[j]%prime+prime)*u)%prime;}basis[i]=v;pivs.push(i);return i;}for(let j=i;j<v.length;j++)v[j]-=x*b[j];}return -1;}
 const G=Array.from({length:n-1},(_,i)=>Array.from({length:n-1},(_,j)=>{
  const a=word[edge(0,i+1)],b=word[edge(0,j+1)],c=i===j?-1:word[edge(i+1,j+1)],v=[0,0,0,0,0];v[a]++;v[b]++;if(c!==-1)v[c]--;
  return v.map((x,l)=>[factor[l],x]).filter(z=>z[1]);
 }));
 for(let i=0;i<n-1;i++)for(let j=i+1;j<n-1;j++)for(let q=j+1;q<n-1;q++)tri.push([i,j,q]);
 const permutations=[[0,1,2,1],[0,2,1,-1],[1,0,2,-1],[1,2,0,1],[2,0,1,1],[2,1,0,-1]];
 for(let a=0;a<tri.length;a++)for(let b=a;b<tri.length;b++){
    const coeff=new Map(),A=tri[a],B=tri[b];
    for(const [i,j,l,sgn]of permutations)for(const [u,x]of G[A[0]][B[i]])for(const [v,y]of G[A[1]][B[j]])for(const [w,z]of G[A[2]][B[l]]){
       const e=u+v+w;coeff.set(e,(coeff.get(e)||0)+sgn*x*y*z);
    }
    for(const id of dmul){const row=new Int32Array(mons.length);for(const [e,c] of coeff)row[indices[degree].get(id+e)]=c;
      const p=add(row);if(p>=0)witness.push([a,b,id,p]);if(witness.length===mons.length)return {rank:witness.length,total:mons.length,witness};}
 }return {rank:witness.length,total:mons.length,witness};
}
function pairWord(base,s,t,h){const edge=(n,i,j)=>i*(2*n-i-1)/2+j-i-1;const w=[];for(let i=0;i<9;i++)for(let j=i+1;j<9;j++)w.push(j<7?+base[edge(7,i,j)]:i<7?Math.floor((j===7?s:t)/5**i)%5:h);return w;}

function signedNine(row) {
 const word=[...row.word].map(Number);
 const edge=(i,j)=>{if(i>j)[i,j]=[j,i];return i*(17-i)/2+j-i-1;};
 const vars=[2,3,5,7,11],H=Array.from({length:9},(_,i)=>Array.from({length:9},(_,j)=>{
   const v=Array(5).fill(0);if(i!==0)v[word[edge(0,i)]]++;if(j!==0)v[word[edge(0,j)]]++;if(i!==j)v[word[edge(i,j)]]--;
   return v.map((c,k)=>[vars[k],c]).filter(x=>x[1]);}));
 const triples=[];for(let i=1;i<=8;i++)for(let j=i+1;j<=8;j++)for(let k=j+1;k<=8;k++)triples.push([i,j,k]);
 const keys=[];for(let i=0;i<5;i++)for(let j=i;j<5;j++)for(let k=j;k<5;k++)keys.push(vars[i]*vars[j]*vars[k]);
 const signs=[[0,1,2,1],[1,2,0,1],[2,0,1,1],[0,2,1,-1],[1,0,2,-1],[2,1,0,-1]];
 const details=row.selected.map(([r,c])=>{const R=triples[r],C=triples[c],v=Array(35).fill(0n),packed=[0,...R,...C].reduceRight((i,x)=>16*i+x,0);
   for(const [a,b,d,t]of signs)for(const [x,i]of H[R[0]][C[a]])for(const [y,j]of H[R[1]][C[b]])for(const [z,k]of H[R[2]][C[d]])v[keys.indexOf(x*y*z)]+=BigInt(t*i*j*k);
   if(v[34]!==0n)throw Error('nonzero pure fifth hue');return {v,packed};});
 const size=34,base=Array(size);
 function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b];}return a;}
 function reduce(x,b){const ax=x[b.p],bx=b.v[b.p];if(!ax)return x;const z=x.map((v,i)=>bx*v-ax*b.v[i]);const denom=z.reduce(gcd,0n);return denom>1n?z.map(t=>t/denom):z;}
 let q=0;for(const {v}of details){let x=[...v.slice(0,size),...Array.from({length:size},(_,i)=>i===q?1n:0n),0n];q++;
   for(let p=0;p<size;p++){if(!x[p])continue;if(!base[p]){base[p]={p,v:x};break;}x=reduce(x,base[p]);}}
 if(base.filter(Boolean).length!==size)throw Error('noninvertible integer system');
 let x=Array(2*size+1).fill(0n);x[0]=x[2*size]=1n;for(const b of base)x=reduce(x,b);
 if(x.slice(0,size).some(Boolean)||!x.at(-1))throw Error('unreduced target');if(x.at(-1)<0n)x=x.map(t=>-t);
 const weights=x.slice(size,2*size).map(t=>-t),scale=x.at(-1);
 for(let j=0;j<35;j++){const total=weights.reduce((s,c,i)=>s+c*details[i].v[j],0n);if(total!==(j===0?scale:0n))throw Error('coefficient mismatch');}
 const terms=weights.flatMap((c,i)=>c?[[details[i].packed,c.toString()]]:[]);
 return {root:row.r,first:row.a,second:row.b,join:row.h,word:row.word,packedWord:word.reduceRight((n,c)=>8n*n+BigInt(c),0n).toString(),scale:scale.toString(),terms};
}
const fs=require('node:fs'),path=require('node:path');
const src=JSON.parse(fs.readFileSync(path.join(__dirname,'seven-anchor-word-banks.json')));
const result=[];for(const [r,a,b]of [[6,1513,63266],[11,1292,64436]])for(let h=0;h<5;h++){
 const word=pairWord(src.seven[r].word,a,b,h),rank=rankCase(9,word,3,101);if(rank.rank!==34)throw Error('wrong cubic rank');result.push(signedNine({r,a,b,h,word:word.join(''),selected:rank.witness.map(v=>v.slice(0,2))}));}
const expected=JSON.parse(fs.readFileSync(path.join(__dirname,'uncapped-twelve-fifth-observer.json'))).certificates;
if(JSON.stringify(result)!==JSON.stringify(expected))throw Error('exact coefficient certificate mismatch');
console.log(JSON.stringify(result));
