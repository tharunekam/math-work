function run(){
 const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],conj=([a,b])=>[a,-b],norm=([a,b])=>a*a+b*b;
 const add=([a,b],[c,d])=>[a+c,b+d],sub=([a,b],[c,d])=>[a-c,b-d],units=[[1n,0n],[0n,1n],[-1n,0n],[0n,-1n]];
 const gcd=(a,b)=>b===0n?a:gcd(b,a%b);
 function seed(code){let gs=[[1n,2n],[2n,3n],[1n,4n],[2n,5n]],u=[0],f=[0];for(let j=1;j<4;j++){u.push((code>>(2*(j-1)))&3);f.push((code>>(6+j-1))&1)}gs=gs.map((z,j)=>f[j]?conj(z):z);let ws=gs.map((g,j)=>mul(units[u[j]],gs.reduce((z,h,k)=>mul(z,j===k?conj(h):h),[1n,0n])));
 let A=[],B=[];for(let i=0;i<3;i++)for(let e=0;e<2;e++)for(let j=0;j<3;j++)for(let f=0;f<2;f++){let w=[i+e,i,j+f,j],z=w.reduce((z,d,k)=>add(z,ws[k].map(t=>BigInt(d)*t)),[0n,0n]);(e^f?B:A).push({w,z,bit:e^f})}
 function sig(w,v){let d=w.map((x,j)=>x-v[j]);return [d.reduce((s,x)=>s+x*x,0),...d.flatMap((x,j)=>d.slice(0,j).map(y=>x*y))].join(",")}
 let C=[...A,...B],good=0,local=new Set(),g=0n;for(let a of C){let by=new Set(),mult=0;for(let t of (a.bit?A:B)){let d=norm(sub(a.z,t.z));local.add(d);g=gcd(g,d);if(d===7685n){by.add(sig(a.w,t.w));mult++}}a.good=by.size>=2;a.mult=mult;good+=a.good}
 if(g!==1n||C.length!==new Set(C.map(x=>x.z.join(","))).size)throw Error("seed");
 let D=[new Set(),new Set()];let max=0n;for(let a of C)for(let t of C){let d=sub(a.z,t.z),v=norm(d);D[a.bit^t.bit].add(d.join(","));if(v>max)max=v}
 if(D[0].size!==125||D[1].size!==100||[...D[0]].some(x=>D[1].has(x)))throw Error("vectors");
 return {code,C,good,localK:local.size,max};
 }
 const primes=[[1100009,728,755],[1200061,469,990],[1800017,631,1184],[2000029,790,1173],[10000121,1261,2900],[100000037,529,9986],[1000000009,3747,31400]];
 for(let [p,a,b] of primes){if(a*a+b*b!==p||p%4!==1)throw Error("representation");for(let d=2;d*d<=p;d++)if(p%d===0)throw Error("not prime")}
 const seeds=new Map([479,95,119].map(code=>[code,seed(code)])),cases=[
 {blocks:[[0],[1]],codes:[95,95],phases:[0,0]},{blocks:[[0],[1]],codes:[479,479],phases:[0,0]},
 {blocks:[[0],[6]],codes:[95,95],phases:[0,1]},{blocks:[[0],[6]],codes:[479,479],phases:[0,1]},
 {blocks:[[0,2],[4,6]],codes:[95,119],phases:[0,3]},{blocks:[[0,2],[4,6]],codes:[479,479],phases:[0,3]}];
 let rows=[];
 for(let c of cases){
 let ps=c.blocks.flat().map(j=>BigInt(primes[j][0])),P=ps.reduce((x,y)=>x*y,1n),gs=c.blocks.map(t=>t.reduce((z,j)=>mul(z,primes[j].slice(1).map(BigInt)),[1n,0n])),ws=gs.map((g,j)=>mul(units[c.phases[j]],gs.reduce((z,h,k)=>mul(z,j===k?conj(h):h),[1n,0n])));
 let ss=c.codes.map(x=>seeds.get(x));if(ps.some(p=>p<=4n*ss.reduce((m,s)=>s.max>m?s.max:m,0n)))throw Error("prime threshold");
 let A=[],B=[];for(let a of ss[0].C)for(let t of ss[1].C){let z=add(mul(a.z,ws[0]),mul(t.z,ws[1]));(a.bit^t.bit?B:A).push({z,good:Number(a.good)+Number(t.good),m:a.mult+t.mult})}
 let n=A.length;if(n!==648||B.length!==n||new Set([...A,...B].map(x=>x.z.join(","))).size!==2*n)throw Error("balanced");
 let D=new Set(),g=0n,mA=[],mB=Array(n).fill(0),baseA=[],baseB=Array(n).fill(0),divisible=ps.map(()=>false),nondiv=ps.map(()=>false),allR=[...A,...B].reduce((r,a)=>norm(a.z)>r?norm(a.z):r,0n);
 let L=P*7685n,L0=P*32045n;
 for(let i=0;i<n;i++){let m=0,m0=0;for(let j=0;j<n;j++){let d=norm(sub(A[i].z,B[j].z));D.add(d);if(g!==1n)g=gcd(g,d);if(d===L){m++;mB[j]++}if(d===L0){m0++;baseB[j]++}for(let k=0;k<ps.length;k++)if(!divisible[k]||!nondiv[k]){if(d%ps[k]===0n)divisible[k]=true;else nondiv[k]=true}}mA.push(m);baseA.push(m0)}
 if(g!==1n||allR>=P*P||!divisible.every(Boolean)||!nondiv.every(Boolean)||Math.min(...baseA,...baseB)<4||mA.some((m,i)=>m<A[i].m)||mB.some((m,i)=>m<B[i].m))throw Error("transport");
 function hist(values){let h={};for(let m of values)h[m]=(h[m]||0)+1;return h}
 rows.push({blocks:c.blocks.map(t=>t.map(j=>primes[j][0])),codes:c.codes,phases:c.phases,n,K:D.size,primitive:true,subperiod:true,active_outer:ps.length,P:String(P),maxR2:String(allR),localK:ss.map(x=>x.localK),localDiameter2:ss.map(x=>String(x.max)),seed_good:ss.map(x=>x.good),A_good_blocks:hist(A.map(x=>x.good)),B_good_blocks:hist(B.map(x=>x.good)),A_exception_multiplicity:hist(mA),B_exception_multiplicity:hist(mB),base_min:Math.min(...baseA,...baseB),edges:n*n});
 }
 return {rows,edges:rows.reduce((s,x)=>s+x.edges,0)};
}
console.log(JSON.stringify(run(),null,2));
