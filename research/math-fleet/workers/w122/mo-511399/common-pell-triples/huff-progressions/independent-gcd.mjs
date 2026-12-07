import assert from 'node:assert/strict';
export function altG(low,high){const gcd=(a,b)=>{while(b){const t=a%b;a=b;b=t;}return a;};
 const end=new Uint32Array(high+2);
 for(let d=1;d<=high;d++)for(let n=d;n<=high;n+=d)end[n+1]++;
 for(let n=1;n<end.length;n++)end[n]+=end[n-1];
 const start=end.slice(),all=new Uint32Array(end[high+1]);
 for(let d=1;d<=high;d++)for(let n=d;n<=high;n+=d)all[start[n]++]=d;
 const tab=n=>all.subarray(end[n],end[n+1]);
 const ker=new Uint32Array(high+1);for(let n=1;n<=high;n++)ker[n]=n;
 for(let k=2;k*k<=high;k++)for(let n=k*k;n<=high;n+=k*k)ker[n]=n/(k*k);
 let tests=0,passing=[];for(let g=low;g<=high;g++){const sets=new Map;for(const L of tab(g))for(const v of tab(L)){const u=L/v;if(v>=u)break;if(gcd(u,v)>1)continue;const k=ker[L];if(!sets.has(k))sets.set(k,[]);sets.get(k).push([u,v,L]);}
 const large=[...sets].filter(([k,v])=>v.length>=6);for(const[k,aa]of large)for(const[v,bb]of large){const map=new Map;for(const[u,w,L]of aa)for(const[r,s,H]of bb){const n=L*(r-s)**2,d=H*(u+w)**2;assert(Number.isSafeInteger(n)&&Number.isSafeInteger(d));const b=gcd(n,d),key=(n/b)+'/'+(d/b);map.set(key,(map.get(key)||0)+1);tests++;}for(const[ratio,m]of map)if(m>=6)passing.push({g,k,v,ratio,m});}}
 return{low,high,tests,passing};}

