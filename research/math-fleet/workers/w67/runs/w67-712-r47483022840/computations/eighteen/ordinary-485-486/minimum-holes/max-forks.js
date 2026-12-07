function makeModel(n,w){
 const F=(1<<n)-1,G=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>F&~(1<<i)&~(1<<j))),ord=[],degs=Array(n).fill(0);
 let s=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)if(w[s++]==='1'){ord.push((1<<i)|(1<<j)|(1<<k));degs[i]++;degs[j]++;degs[k]++;G[i][j]&=~(1<<k);G[i][k]&=~(1<<j);G[j][i]&=~(1<<k);G[j][k]&=~(1<<i);G[k][i]&=~(1<<j);G[k][j]&=~(1<<i);}
 if(s!==w.length)throw Error('word');
 const opts=G.map((g,i)=>{const l=[];function rec(mask,V,k){l.push([mask,k]);for(let b=V;b;b&=b-1){const t=b&-b,j=31-Math.clz32(t);rec(mask|t,(b^t)&g[j],k+1);}}rec(0,F^(1<<i),0);return l.sort((a,b)=>b[1]-a[1]);});
 return {n,F,ord,degs,opts};
}
function maxFork(M,early=-1){const {n,F,opts}=M,allowed=opts.map((s,i)=>F^(1<<i)),cache=opts.map(()=>new Map),C=x=>x*(x-1)/2;
 function first(i,r){const v=cache[i].get(r);if(v!==undefined)return v;for(const pair of opts[i])if(!(pair[0]&~r)){cache[i].set(r,pair);return pair;}throw Error();}
 const rows=opts.map(s=>s[0]);let lb=0,best=[],nodes=0;function visit(){nodes++;const sum=rows.reduce((a,z)=>a+C(z[1]),0);if(sum<=lb||early>=0&&sum<early)return;let most=-1,u=-1,v=-1,dec1,dec2,used=0,loss=0;
 for(let i=0;i<n;i++)for(let b=rows[i][0]&~((2<<i)-1);b;b&=b-1){const s=b&-b,j=31-Math.clz32(s);if(!(rows[j][0]>>i&1))continue;const x=first(i,allowed[i]^s),y=first(j,allowed[j]^(1<<i)),d1=C(rows[i][1])-C(x[1]),d2=C(rows[j][1])-C(y[1]);if(!(used&(s|(1<<i)))&&d1&&d2){used|=s|(1<<i);loss+=Math.min(d1,d2);if(sum-loss<=lb||early>=0&&sum-loss<early)return;}const key=100*Math.min(d1,d2)+d1+d2;if(key>most){most=key;u=i;v=j;dec1=x;dec2=y;}}
 if(u<0){lb=sum;best=rows.map(z=>z[0]);return;}const branches=[[u,v,dec1],[v,u,dec2]].sort((a,b)=>b[2][1]-a[2][1]);for(const [i,j,z] of branches){const x=rows[i],bit=1<<j;allowed[i]^=bit;rows[i]=z;visit();rows[i]=x;allowed[i]^=bit;if(early>=0&&lb>=early)return;}}
 visit();return {lb,best,nodes};}
function simultaneous(M,K){const s=M.opts.map((v,i)=>[i,v.filter(z=>z[1]===K).map(z=>z[0])]).filter(z=>z[1].length).sort((a,b)=>a[1].length-b[1].length);let best=0,nodes=0;const picked=[];
 function rec(i,count){nodes++;if(i===s.length){best=Math.max(best,count);return;}if(count+s.length-i<=best)return;const [v,L]=s[i];for(const m of L){if(picked.some(([w,r])=>(m>>w&1)&&(r>>v&1)))continue;picked.push([v,m]);rec(i+1,count+1);picked.pop();}rec(i+1,count);}
 rec(0,0);return {max:best,nodes};}
