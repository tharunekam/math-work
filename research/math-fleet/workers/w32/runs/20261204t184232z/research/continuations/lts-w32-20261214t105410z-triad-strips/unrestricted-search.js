function search(input){
 let s=109934711;const rand=()=>{s=(Math.imul(1664525,s)+1013904223)>>>0;return s/4294967296},ri=n=>Math.floor(rand()*n),mod=(x,p)=>(x%p+p)%p,N=([x,y],[u,v]=[0,0])=>(x-u)**2-(x-u)*(y-v)+(y-v)**2,key=a=>a.join(","),gcd=(a,b)=>b?gcd(b,a%b):a;
 let rows=[];
 for(let row of input.rows){let {n,si,ps,qs,roots,P,sets}=row,R2=row.actualR2,h=Math.ceil(2*Math.sqrt(R2/3)),S=sets.map(a=>a.map(v=>new Set(v))),pool=[];
 for(let x=-h;x<=h;x++)for(let y=-h;y<=h;y++)if(N([x,y])<=R2&&ps.every((p,i)=>S[i][0].has(mod(x+roots[i][0]*y,p))!==S[i][1].has(mod(x+roots[i][1]*y,p))))pool.push([x,y]);
 let ids=new Map(pool.map((a,i)=>[key(a),i])),a=row.A.map(x=>ids.get(key(x))),b=row.B.map(x=>ids.get(key(x))),M=pool.length,dist=Array.from({length:M},(_,i)=>Int32Array.from(pool.map(x=>N(pool[i],x))));
 if(a.some(x=>x===undefined)||b.some(x=>x===undefined))throw Error("init");
 let counts=new Int32Array(4*R2+1),K=0,used=new Uint8Array(M);const adjust=(L,d)=>{let c=counts[L];counts[L]+=d;if(counts[L]<0)throw Error("negative");if(c===0&&counts[L]>0)K++;if(c>0&&counts[L]===0)K--};
 function reset(aa,bb){a=aa.slice();b=bb.slice();counts.fill(0);used.fill(0);K=0;for(let i of a.concat(b))used[i]=1;for(let i of a)for(let j of b)adjust(dist[i][j],1)}
 function swap(i,j){let x=a[i],y=b[j];for(let k=0;k<n;k++)if(k!==j){adjust(dist[x][b[k]],-1);adjust(dist[y][b[k]],1)}for(let k=0;k<n;k++)if(k!==i){adjust(dist[a[k]][y],-1);adjust(dist[a[k]][x],1)}a[i]=y;b[j]=x}
 function replace(side,i,x){let A=side?b:a,B=side?a:b,y=A[i];if(used[x])throw Error("occupied");for(let j of B){adjust(dist[y][j],-1);adjust(dist[x][j],1)}used[y]=0;used[x]=1;A[i]=x;return y}
 function valid(){let g=0,flags=Array(ps.length).fill(false);for(let L=1;L<counts.length;L++)if(counts[L]){g=gcd(g,L);for(let i=0;i<ps.length;i++)if(L%ps[i]===0)flags[i]=true}return g===1&&flags.every(Boolean)}
 reset(a,b);if(K!==row.K||!valid())throw Error("baseline");let best={a:a.slice(),b:b.slice(),K},accept=0,uphill=0,physical=0;
 for(let t=0;t<60000;t++){if(t%10000===0)reset(best.a,best.b);let old=K,i=ri(n),j=ri(n),side=ri(2),x=ri(M),v=rand()<0.65,y;if(v){swap(i,j)}else{if(used[x])continue;y=replace(side,i,x)}
 let d=K-old,T=1.2*(1-(t%10000)/10000);if(d>0&&rand()>=Math.exp(-d/T)||!valid()){if(v)swap(i,j);else replace(side,i,y);if(K!==old)throw Error("rollback");continue}
 accept++;if(d>0)uphill++;if(!v)physical++;if(K<best.K)best={a:a.slice(),b:b.slice(),K}
 }
 reset(best.a,best.b);let A=a.map(x=>pool[x]),B=b.map(x=>pool[x]),palette=[];for(let i=0;i<counts.length;i++)if(counts[i])palette.push(i);let full=new Set;for(let x of A)for(let y of B)full.add(N(x,y));if(full.size!==K||palette.some(L=>!full.has(L)))throw Error("recheck");
 rows.push({si,n,ps,qs,roots,P,sets,A,B,K,previousK:row.K,sixfoldK:row.previousK,actualR2:Math.max(...A.concat(B).map(x=>N(x))),radiusCap2:R2,poolSize:M,palette,accept,uphill,physical})
 }
 return{kind:"RESEARCH_ONLY",seed:109934711,rows}
}
console.log(JSON.stringify(search(JSON.parse(require('fs').readFileSync(process.argv[2],'utf8'))),null,2));
