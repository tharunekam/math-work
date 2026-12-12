import assert from 'node:assert/strict';
const mod=x=>(x%3+3)%3;
const vectors=n=>Array.from({length:3**n},(_,i)=>Array.from({length:n},(_,j)=>Math.floor(i/3**(n-j-1))%3));
const P=vectors(3).filter(v=>v.find(x=>x!==0)===1), M=vectors(6), n=M.length;
const V=M.map(m=>P.map(p=>mod(m[0]*p[0]+m[1]*p[1]+m[2]*p[2])*3+mod(m[3]*p[0]+m[4]*p[1]+m[5]*p[2])));
const K=Array.from({length:n},()=>new Int8Array(n).fill(-1));
for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){let k=-1;for(let p=0;p<P.length;p++)if(V[i][p]===V[j][p]){if(k>=0){k=-1;break}k=p}K[i][j]=K[j][i]=k;}
const fixed=M.findIndex(m=>m.join(',')==='1,0,0,0,1,0');
const off=(a,b)=>Math.floor(a/3)!==Math.floor(b/3)&&a%3!==b%3;
// -1 invalid rank, otherwise bitmask of pair kernels where some third map fails off-axis.
function mask(a){let m=0;for(let i=0;i<a.length;i++)for(let j=i+1;j<a.length;j++){let u=a[i],v=a[j],k=K[u][v];if(k<0)return -1;for(let l=0;l<a.length;l++)if(l!==i&&l!==j&&!off(V[a[l]][k],V[u][k]))m|=1<<k;}return m;}
const singleton=m=>m>0&&(m&(m-1))===0;
const C=[];for(let i=0;i<n;i++)if(i!==0&&i!==fixed){let m=mask([0,fixed,i]);if(m===0||singleton(m))C.push(i);}
const counts={};let tested=0,zero=0,accepted=0;
const pattern=(a,p)=>{const counts=new Map();for(const i of a)counts.set(V[i][p],1+(counts.get(V[i][p])??0));return [...counts.values()].sort((a,b)=>b-a).join(',');};
const quad=[];
for(let i=0;i<C.length;i++)for(let j=i+1;j<C.length;j++){tested++;const a=[0,fixed,C[i],C[j]],m=mask(a);if(m===0)zero++;if(!singleton(m))continue;accepted++;const p=31-Math.clz32(m),k=pattern(a,p);counts[k]=(counts[k]??0)+1;quad.push({i,j,m,p});}
const fiveCounts={};let fiveTested=0;
for(const {i,j,m,p} of quad)for(let k=j+1;k<C.length;k++){fiveTested++;const a=[0,fixed,C[i],C[j],C[k]];if(mask(a)!==m)continue;const pat=pattern(a,p);fiveCounts[pat]=(fiveCounts[pat]??0)+1;}
assert.equal(C.length,279);assert.equal(zero,0);assert.equal(accepted,555);assert.deepEqual(counts,{'3,1':144,'2,2':216,'4':195});
assert.equal(fiveTested,51712);assert.deepEqual(fiveCounts,{'5':485});
console.log(JSON.stringify({points:P.length,maps:n,fixed,thirdCandidates:C.length,quadruplesTested:tested,zeroBadChartQuadruples:zero,oneBadChartQuadruples:accepted,counts,fiveTested,fiveCounts},null,2));
