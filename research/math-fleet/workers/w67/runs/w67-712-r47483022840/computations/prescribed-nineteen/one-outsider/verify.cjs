'use strict';
const fs=require('node:fs'),path=require('node:path');
function choose(n,k){if(k<0||k>n||n<0)return 0;let v=1;for(let i=1;i<=k;i++)v=v*(n+1-i)/i;return v;}
const M=[0,0,0,1,3,7,14,23,36,54,75,102,136,174,220,275,335,405,486];

function initial(){
 let F=M.map((m,n)=>Array(Math.max(1,n)).fill(m));let reductions=[[11,5,101],[11,6,99],[11,7,97],[12,6,133],[12,7,130],[13,7,171],[13,8,168],[14,6,219],[14,7,217],[14,8,214],[15,6,274],[15,7,272],[15,8,269],[16,7,334],[17,7,404]];
 for(const [n,s,m] of reductions)for(let i=s;i<n;i++)F[n][i]=Math.min(F[n][i],m);
 for(let n=3;n<F.length;n++)for(let s=0;s<n;s++)F[n][s]=Math.min(F[n][s],M[n-1]+choose(n-1,2)-choose(s,2));
 return F;
}
const receipt=JSON.parse(fs.readFileSync(path.join(__dirname,'centre-bounds.json'),'utf8'));
const F=initial(),types=[[0,0,3],[0,1,2],[0,2,1],[0,3,0],[1,0,2],[1,1,1]],key=(n,s)=>n+':'+s;
const proofs=new Map(receipt.trace.map(r=>[key(r.n,r.s),r]));
for(let n=4;n<=18;n++)for(let s=0;s<n;s++){
 if(s)F[n][s]=Math.min(F[n][s],F[n][s-1]);const r=proofs.get(key(n,s));if(!r)continue;
 const denom=BigInt(r.den),lhs=Array(6).fill(0n);let rhs=0n;
 for(const [id,w] of r.weights){const weight=BigInt(w);if(weight<0n)throw Error('negative multiplier');
 let c,b;if(id[0]==='ordinary'){if(id[1]!==n)throw Error('wrong order');c=Array(6).fill(1);b=M[n];}
 else if(id[0]==='physical'){const h=id[1];c=types.map((_,j)=>+(h===j));b=choose(s,types[h][1])*choose(n-1-s,types[h][2]);}
 else{const [z,i,j,k,p]=id;if((z!==0&&z!==1)||k!==z+i+j||k>=n||k<3||i>s||j>n-1-s||p!==(z?F[k][i]:M[k]))throw Error('invalid hereditary premise');
 c=types.map(([d,x,y])=>d>z?0:choose(s-x,i-x)*choose(n-1-s-y,j-y));b=p*choose(s,i)*choose(n-1-s,j);}
 for(let j=0;j<6;j++)lhs[j]+=weight*BigInt(c[j]);rhs+=weight*BigInt(b);}
 if(lhs.some(x=>x<denom)||Number(rhs/denom)!==r.upper)throw Error('integer dual failed');
 F[n][s]=Math.min(F[n][s],r.upper);}
if(JSON.stringify(F[17])!==JSON.stringify(receipt.F[17]))throw Error('incorrect propagated row');
const equality=[];for(let s=0;s<=16;s++){if(F[17][s]+s>412)throw Error('support');if(F[17][s]+s===412)equality.push([F[17][s],s]);}
if(JSON.stringify(equality)!=='[[404,8]]')throw Error('equality');
function audit(w){
 const S=new Set(w.edges),n=w.n??w.order,[a,b]=w.pair,root=(1<<a)|(1<<b);
 if(S.size!==w.size||[...S].some(e=>e<=0||e>=1<<n||e.toString(2).split('1').length!==4))throw Error('physical family');
 const c=[...S].filter(e=>(e&root)===root).length;let four=0;
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)for(let l=k+1;l<n;l++){const m=(1<<i)|(1<<j)|(1<<k)|(1<<l);four++;if([i,j,k,l].every(v=>S.has(m^(1<<v))))throw Error('tetrahedron');}
 return [n,c,S.size,four];
}
function cyclic(m){
 const sizes=[Math.floor((m+2)/3),Math.floor((m+1)/3),Math.floor(m/3)],p=Array.from({length:m},(_,i)=>i<sizes[0]?0:i<sizes[0]+sizes[1]?1:2),edges=[];
 const colors=[0,1,0],single=m,double=m+1;
 for(let i=0;i<m;i++){edges.push(1<<single|1<<double|1<<i);for(let j=i+1;j<m;j++){
 const a=p[i],b=p[j],mark=a===b?1-colors[a]:((a+1)%3===b?colors[a]:colors[b]);edges.push(1<<i|1<<j|1<<(m+mark));
 for(let k=j+1;k<m;k++){const c=p[k],v=[0,0,0];v[a]++;v[b]++;v[c]++;
 if((v[0]===1&&v[1]===1)||(v.some((x,h)=>x===2&&v[(h+1)%3]===1)))edges.push(1<<i|1<<j|1<<k);
 }}}
 const F=new Set(edges);let four=0;for(let i=0;i<m+2;i++)for(let j=i+1;j<m+2;j++)for(let k=j+1;k<m+2;k++)for(let l=k+1;l<m+2;l++){four++;const t=1<<i|1<<j|1<<k|1<<l;if([i,j,k,l].every(x=>F.has(t^1<<x)))throw Error('K4');}
 return {order:m+2,old:m,edges,pair:[m,m+1],size:F.size,four,core:F.size-m-m*(m-1)/2};
}
function cyclicOut(m){
 const F=cyclic(m).edges.filter(x=>x<1<<m),E=new Set(F),parts=Array.from({length:m},(_,i)=>i<Math.floor((m+2)/3)?0:i<Math.floor((m+2)/3)+Math.floor((m+1)/3)?1:2);
 let best=null;
 for(let mask=0;mask<64;mask++){const groups=[[0,1,2],[1,3,4],[2,4,5]],c=(i,j)=>mask>>groups[parts[i]][parts[j]]&1;let ok=true;
 for(let t of F){let bits=[];for(let m=t;m;m&=m-1)bits.push(31-Math.clz32(m&-m));const [a,b,d]=bits;if(c(a,b)===c(b,d)&&c(a,b)===c(a,d)){ok=false;break;}}if(!ok)continue;
 for(let z=0;z<m;z++){let elig=0;const L=Array(m).fill(0);for(let x=0;x<m;x++)if(x!==z){let g=true;for(let y=0;y<m;y++)if(x!==y&&z!==y&&E.has(1<<z|1<<x|1<<y)){L[x]|=1<<y;if(c(x,y)===c(z,y))g=false;}if(g)elig|=1<<x;}
 let max=0,maskD=0;function rec(l,k,b){if(k>max){max=k;maskD=b;}while(l){if(k+l.toString(2).split('1').length-1<=max)return;let i=l&-l;l^=i;rec(l&~L[31-Math.clz32(i)],k+1,b|i);}}rec(elig,0,0);
 if(!best||max>best.double){let edges=F.slice();for(let a=0;a<m;a++){if(a!==z)edges.push(3<<m|1<<a);for(let b=a+1;b<m;b++){const col=c(a,b),p=1<<a|1<<b;edges.push(1<<(m+col)|p);if((p&1<<z)&&(p&maskD))edges.push(1<<(m+1-col)|p);}}best={n:m+2,old:F.length,pair:[m,m+1],degree:m-1,size:edges.length,edges,root:z,mask,parts,double:max,doubleSet:maskD};}
 }}
 return best;
}
const binding18=F[18].map((x,i)=>[x,i]).filter(([q,s])=>q+s===492);if(Math.max(...F[18].map((q,s)=>q+s))!==492)throw Error("order18 support");
const results=[audit(cyclicOut(18)),audit(cyclicOut(16)),audit(cyclicOut(17)),audit(cyclic(17)),audit(cyclic(18))];
if(JSON.stringify(results)!=='[[20,17,662,4845],[18,15,476,3060],[19,16,563,3876],[19,17,558,3876],[20,18,657,4845]]')throw Error('unexpected physical results');
console.log(JSON.stringify({dualCertificates:proofs.size,maximum:412,equality,binding18,results}));
