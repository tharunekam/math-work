'use strict';
const {mixedRows}=require('./ten-core-seven-to-nineteen-nine.cjs'),{impossible}=require('./positive-rank-cone.cjs');
const gcd=(a,b)=>{a=Math.abs(a);b=Math.abs(b);while(b){const q=a%b;a=b;b=q;}return a;};
function gramSpan(word,n){const vals=[...new Set(word)].sort((a,b)=>a-b),w=word.map(x=>vals.indexOf(x));return positiveCubicRows(mixedRows(w,n,true));}
function positiveCubicRows(R){if(!R.length)return true;
 const same=r=>{let pos=false,neg=false;for(const x of r){pos||=x>0;neg||=x<0;if(pos&&neg)return false;}return pos!==neg;};
 if(R.some(same))return false;const N=R[0].length,piv=[];let h=0;
 for(let j=0;j<N&&h<R.length;j++){let p=-1;for(let i=h;i<R.length;i++)if(R[i][j]&&(p<0||Math.abs(R[i][j])<Math.abs(R[p][j])))p=i;if(p<0)continue;
 [R[p],R[h]]=[R[h],R[p]];const A=R[h],a=A[j];
 for(let i=0;i<R.length;i++)if(i!==h&&R[i][j]){const B=R[i],b=B[j],g=gcd(a,b),r=B.map((v,k)=>v*(a/g)-A[k]*(b/g));
 if(r.some(v=>!Number.isSafeInteger(v)||Math.abs(v)>8000000))return true;if(same(r))return false;const fac=r.reduce(gcd,0);R[i]=fac>1?r.map(v=>v/fac):r;}piv.push(j);h++;}
 const free=Array.from({length:N},(_,i)=>i).filter(i=>!piv.includes(i));if(!free.length)return false;if(free.length>22)return true;
 // Every pivot monomial must be a strictly positive expression in the free positive monomials.
 const lt=piv.map((j,i)=>free.map(k=>-Math.sign(R[i][j])*R[i][k]));return !impossible(lt,free.length,40);}
function markedGram(n,maxK=6,excludedSeven=null){const limit=excludedSeven?Math.max(maxK,7):maxK;const id=Array.from({length:n},()=>[]);let z=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)id[i][j]=id[j][i]=z++;
 const cache=new Map();return dom=>{const fixed=new Uint16Array(n);for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){const m=dom[id[i][j]];if(!(m&(m-1)))fixed[i]|=1<<j;}
 function visit(S,pool){if(S.length>=5){const r=[];for(let i=0;i<S.length;i++)for(let j=i+1;j<S.length;j++)r.push(32-Math.clz32(dom[id[S[i]][S[j]]]));
 const vals=[...new Set(r)].sort((a,b)=>a-b),key=r.map(v=>vals.indexOf(v)).join('');if(S.length===7&&excludedSeven?.has(key))return false;if(S.length<=maxK){let ok=cache.get(key);if(ok===undefined){ok=gramSpan(r,S.length);if(cache.size<100000)cache.set(key,ok);}if(!ok)return false;}if(S.length===limit)return true;}
 for(let p=pool;p;p&=p-1){const i=31-Math.clz32(p&-p);if(!visit([...S,i],p&fixed[i]))return false;}return true;}return visit([],(1<<n)-1);};}
module.exports={gramSpan,markedGram,positiveCubicRows};
