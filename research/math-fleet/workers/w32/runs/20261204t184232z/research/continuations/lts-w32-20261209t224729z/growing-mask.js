function experiment(){
 const assert=(x,m)=>{if(!x)throw Error(m)};
 const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], norm=([a,b])=>a*a+b*b, sum=([a,b],[c,d])=>[a+c,b+d],key=a=>a.join(","),abs=x=>x<0n?-x:x;
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return abs(a)};
 const gauss=p=>{for(let x=1;x*x<p;x++){let y=Math.sqrt(p-x*x);if(Number.isInteger(y))return [BigInt(x),BigInt(y)]}throw Error("split")};
 const prime=p=>{for(let i=2;i*i<=p;i++)if(p%i===0)return false;return p>1};
 const divides=([x,y],[a,b])=>{let q=a*a+b*b;return (x*a+y*b)%q===0n&&(y*a-x*b)%q===0n};
 const dist=(a,b)=>norm(sum(a,b));
 const order=(a,b)=>norm(a)<norm(b)?-1:norm(a)>norm(b)?1:key(a).localeCompare(key(b));
 let seed=192351;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 let out=[];
 for(let k of [3,4,5]){
 const lo=[5,13,17,29,37].slice(0,k),hi=[1009,1013,1021,1033,1049].slice(0,k),ps=lo.concat(hi);assert(ps.every(prime),"primality");const gs=ps.map(gauss),q=ps.reduce((a,x)=>a*BigInt(x),1n);
 let types=[];for(let i=0;i<k;i++)for(let j=k;j<2*k;j++){let g=gs.reduce((a,x,t)=>t===i||t===j?a:mul(a,x),[1n,0n]);types.push({i,j,g})}
 let cap=types.reduce((m,t)=>norm(t.g)>m?norm(t.g):m,0n)*49n;
 for(let t of types){t.pool=[];for(let x=-20;x<=20;x++)for(let y=-20;y<=20;y++){let a=mul(t.g,[BigInt(x),BigInt(y)]);if((a[0]>0n||a[0]===0n&&a[1]>0n)&&norm(a)<=cap&&!divides(a,gs[t.i])&&!divides(a,gs[t.j]))t.pool.push(a)}t.pool.sort(order);assert(t.pool.length>=8,"pool")}
 for(let quota of [4,8]){
 let A=types.flatMap(t=>t.pool.slice(0,quota));let original=A.slice();let n=A.length;let hist=new Map();const add=(a,d)=>{let c=(hist.get(a)||0)+d;if(c)hist.set(a,c);else hist.delete(a);assert(c>=0,"count")};
 for(let i=0;i<n;i++)for(let j=i;j<n;j++)add(dist(A[i],A[j]),1);
 let base=hist.size,accepted=0,trials=0;for(let iter=0;iter<8*n;iter++){let i=rand(n),t=types[Math.floor(i/quota)],a=t.pool[rand(t.pool.length)];if(A.some(x=>key(x)===key(a)))continue;trials++;let before=hist.size,old=A[i];for(let j=0;j<n;j++)add(dist(old,A[j]),-1);A[i]=a;for(let j=0;j<n;j++)add(dist(a,A[j]),1);
 if(hist.size<before)accepted++;else{for(let j=0;j<n;j++)add(dist(a,A[j]),-1);A[i]=old;for(let j=0;j<n;j++)add(dist(old,A[j]),1)}
 }
 const check=arr=>{let D=new Set(),g=0n,coverage=0,min=2*k,max=0;for(let a of arr)for(let b of arr){let v=sum(a,b),z=norm(v);D.add(z);g=gcd(g,z);let mask=gs.map(t=>divides(v,t));assert(mask.slice(0,k).filter(Boolean).length>=k-2&&mask.slice(k).filter(Boolean).length>=k-2,"coverage");coverage++;let cnt=mask.filter(Boolean).length;min=Math.min(min,cnt);max=Math.max(max,cnt)}assert(new Set(arr.map(key)).size===n,"unique");assert(arr.every(x=>norm(x)<=cap),"cap");return {K:D.size,gcd:g.toString(),coverage,min,max,actualSquareRadius:arr.reduce((m,a)=>norm(a)>m?norm(a):m,0n).toString()}};
 let control=check(original),best=check(A);assert(best.K===hist.size&&control.K===base,"hist mismatch");out.push({k,lo,hi,quota,n,q:q.toString(),cap:cap.toString(),mass:ps.reduce((s,p)=>s+Math.log(p)/p,0),pools:types.map(t=>t.pool.length),trials,accepted,control,best,original:original.map(a=>a.map(String)),A:A.map(a=>a.map(String))})
 }
 }return out
}
console.log(JSON.stringify(experiment(),null,2));
