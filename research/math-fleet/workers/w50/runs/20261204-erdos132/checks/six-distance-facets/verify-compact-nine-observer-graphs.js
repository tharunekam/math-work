'use strict';
const fs=require('node:fs'),path=require('node:path');
const get=n=>fs.readFileSync(path.join(__dirname,n),'utf8');
const bank=JSON.parse(get('seven-anchor-word-banks.json')),report=require('./check-eleven-sparse-seven-four-hue.js')(bank,true);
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

function findSignedNine(row) {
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
   return {v,packed};});

 const size=35,num=details.length,base=Array(size);
 function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b];}return a;}
 function reduce(x,b){const ax=x[b.p],bx=b.v[b.p];if(!ax)return x;const z=x.map((v,i)=>bx*v-ax*b.v[i]);const denom=z.reduce(gcd,0n);return denom>1n?z.map(t=>t/denom):z;}
 let q=0;for(const {v}of details){let x=[...v,...Array.from({length:num},(_,i)=>i===q?1n:0n),0n];q++;
   for(let p=0;p<size;p++){if(!x[p])continue;if(!base[p]){base[p]={p,v:x};break;}x=reduce(x,base[p]);}}
 const options=[];for(let i=0;i<5;i++)options.push([i,0]);for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)options.push([i,j+1]);
 let targets=[];for(const f of options)targets.push([f,f,f]);for(let i=0;i<options.length;i++)for(let j=i;j<options.length;j++)for(let k=j;k<options.length;k++){if(i===k)continue;targets.push([options[i],options[j],options[k]]);}
 for(const factors of targets){let mon=[[1,1n]];for(const [i,c] of factors){const t=[];for(const [e,v]of mon){t.push([e*vars[i],v]);if(c)t.push([e*vars[c-1],-v]);}mon=t;}
   const target=Array(size).fill(0n);for(const [m,v]of mon)target[keys.indexOf(m)]+=v;
   let x=[...target,...Array(num).fill(0n),1n];let fail=false;for(let j=0;j<size;j++){if(x[j]===0n)continue;if(!base[j]){fail=true;break;}x=reduce(x,base[j]);}if(fail)continue;
   if(!x.at(-1))throw Error('zero scale');if(x.at(-1)<0n)x=x.map(t=>-t);const weights=x.slice(size,size+num).map(t=>-t),scale=x.at(-1);
   for(let j=0;j<size;j++){const total=weights.reduce((s,c,i)=>s+c*details[i].v[j],0n);if(total!==target[j]*scale)throw Error('coefficient mismatch');}
   return {root:row.r,first:row.a,second:row.b,join:row.h,word:row.word,packedWord:word.reduceRight((n,c)=>8n*n+BigInt(c),0n).toString(),scale:scale.toString(),factors,terms:weights.flatMap((c,i)=>c?[[details[i].packed,c.toString()]]:[])};
 }return null;}

function cliqueCounts(bank,stars,pairs,n=12){
 const rows=[],bad=[],mass=[];for(let r=0;r<36;r++){const v=stars.filter(z=>z[0]===r).map(z=>z[1][0]),opts=new Map(),base=Array(5).fill(0);for(const c of bank.seven[r].word)base[+c]++;
  for(const [root,[s,t],h] of pairs){if(root===r){let k=s*78125+t,cs=opts.get(k)||[];cs.push(+h);opts.set(k,cs);}}
  let sets=0,assignments=0,mult=0;const m=n-7;
  function rec(ss,edges,start,base){if(ss.length!==m){for(let j=start;j<v.length;j++){const s=v[j],joins=ss.map(a=>opts.get(a*78125+s));if(joins.some(x=>!x))continue;let f=base.slice();for(let t=0;t<7;t++)f[Math.floor(s/5**t)%5]++;rec(ss.concat(s),edges.concat(joins),j+1,f);}return;}sets++;
    let total=edges.reduce((s,x)=>s*x.length,1);mult+=total;
    function check(i,f){if(i<edges.length){for(const c of edges[i]){f[c]++;check(i+1,f);f[c]--;}return;}assignments++;if(f.filter(c=>c>0&&c<=n).length<2)bad.push([r,ss,f.slice()]);}check(0,base);
  }rec([],[],0,base);rows.push([r,sets,assignments]);}return {rows,bad};}

function from36(code){if(code[0]==='-')return -from36(code.slice(1));let x=0n;for(const c of code){const v=parseInt(c,36);if(!Number.isInteger(v)||v>35)throw Error('digit');x=36n*x+BigInt(v);}return x;}
const records=get('compact-nine-observer-blockers.pack').trim().split(/\r?\n/),byKey=new Map();
for(const row of records){const [r,a,b,c,scale,factors,terms]=row.split('/');const h=[r,a,b,c].map(x=>Number(from36(x)));
 const dots=terms.split(',').map(t=>t.split('.')).map(([p,v])=>[Number(from36(p)),from36(v).toString()]);
 byKey.set(h.join(':'),{scale:from36(scale).toString(),factors:factors.match(/../g).map(s=>[+s[0],+s[1]]),terms:dots});}
if(byKey.size!==722)throw Error('certificate count');
const raw=report.proof.acceptedLayers.filter(x=>x[1].length===2),stars=report.proof.acceptedLayers.filter(x=>x[1].length===1),retained=[];
for(const [r,[a,b],t] of raw){
 const h=+t,key=[r,a,b,h].join(':'),w=pairWord(bank.seven[r].word,a,b,h),cert=byKey.get(key);
 if(!cert){retained.push([r,[a,b],t]);continue;}
 const corners=rankCase(9,w),meaning=findSignedNine({r,a,b,h,word:w.join(''),selected:corners.witness.map(v=>v.slice(0,2))});
 const matches=meaning&&JSON.stringify([meaning.scale,meaning.factors,meaning.terms])===JSON.stringify([cert.scale,cert.factors,cert.terms]);
 if(!matches)throw Error('signed identity mismatch '+key);
}
const graphs=Array.from({length:36},(_,r)=>({base:bank.seven[r].word,stars:stars.filter(x=>x[0]===r).map(x=>x[1][0]),pairs:retained.filter(x=>x[0]===r).map(([root,[a,b],h])=>[a,b,+h])}));
if(JSON.stringify(graphs)!==JSON.stringify(JSON.parse(get('compact-nine-observer-graphs.json'))))throw Error('graph changed');
for(const g of graphs)if(new Set(g.pairs.map(([a,b])=>a+':'+b)).size!==g.pairs.length)throw Error('multiple hues per joined pair');
const receipt=JSON.parse(get('compact-nine-observer-census.json'));
for(let n=8;n<=14;n++){const o=cliqueCounts(bank,stars,retained,n),t=o.rows.reduce((s,x)=>s+x[2],0);if(o.bad.length||t!==receipt.all_words_at_order[n])throw Error('clique grade '+n);}
console.log('722 exact signed cubic identities; 484 pair colours; 315/77/2/0 complete cliques at 11/12/13/14 sites.');
