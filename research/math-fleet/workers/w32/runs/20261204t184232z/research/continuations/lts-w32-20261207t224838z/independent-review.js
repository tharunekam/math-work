// Run: node independent-review.js rotation-experiment.json
function independentReview(report){
 function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){let r=a%b;a=b;b=r}return a}
 const norm=(x,y)=>x*x+y*y, divisible=(x,y,a,b)=>{let q=norm(a,b);return (x*a+y*b)%q===0&&(y*a-x*b)%q===0};
 let stats={pinTests:0,labels:0,collisions:0,strictInjectivePins:0,nonunitPins:0,maxFiber:0,completePairs:0};
 for(let v=1;v<=14;v++)for(let u=0;u<=v;u++){if(gcd(BigInt(v),BigInt(u))!==1n||(u+v)%2===0)continue;const divs=[];
 for(let x=-20;x<=20;x++)for(let y=-20;y<=20;y++){if((x||y)&&divisible(v,u,x,y))divs.push([x,y])}
 divs.sort((a,b)=>norm(...b)-norm(...a));
 for(let ax=-4;ax<=4;ax++)for(let ay=-4;ay<=4;ay++){if(!ax&&!ay)continue;stats.pinTests++;let [gx,gy]=divs.find(([x,y])=>divisible(ax,ay,x,y)),gn=norm(gx,gy),dx=(v*gx+u*gy)/gn,dy=(u*gx-v*gy)/gn,dn=norm(dx,dy);
 if(gn>1)stats.nonunitPins++;const aX=v*ax+u*ay,aY=v*ay-u*ax;let rows=[];
 for(let x=-5;x<=5;x++)for(let y=-5;y<=5;y++){let X=aX-v*x+u*y,Y=aY-u*x-v*y;rows.push([X*X+Y*Y,x,y]);stats.labels++}
 rows.sort((a,b)=>a[0]-b[0]);let max=0;
 for(let i=0;i<rows.length;){let j=i+1;while(j<rows.length&&rows[j][0]===rows[i][0])j++;max=Math.max(max,j-i);let k=Math.floor(Math.sqrt(200/dn));if(j-i>Math.min((k+1)**2,2*(k+1)))throw Error("packing bound");for(let r=i;r<j;r++)for(let s=i;s<r;s++){let x=rows[r][1]-rows[s][1],y=rows[r][2]-rows[s][2];stats.collisions++;if(!divisible(x,-y,dx,dy))throw Error("coset collision")}i=j;}
 if(dn>200){stats.strictInjectivePins++;if(max!==1)throw Error("injection")}stats.maxFiber=Math.max(stats.maxFiber,max);
 }}
 const pts=[];for(let x=-1;x<=1;x++)for(let y=-1;y<=1;y++)if(x||y)pts.push([x,y]);
 let masks=[];for(let m=0;m<256;m++){let a=pts.filter((_,i)=>m&(1<<i));if(a.length===4)masks.push(a)}
 let scopes=[];for(let item of report.scopes){let [v,u]=item.w.map(Number),accepted=0,best=Infinity;for(let A of masks)for(let B of masks){let aa=A.map(([x,y])=>[v*x+u*y,v*y-u*x]),bb=B.map(([x,y])=>[v*x-u*y,u*x+v*y]);if(aa.some(([x,y])=>bb.some(([X,Y])=>x===X&&y===Y)))continue;accepted++;let vals=[];for(let [x,y] of aa)for(let [X,Y] of bb){vals.push((x-X)**2+(y-Y)**2);stats.completePairs++}best=Math.min(best,new Set(vals).size)}if(accepted!==item.accepted||best!==item.best)throw Error("scope");scopes.push({w:item.w,accepted,best})}
 for(let [k,v] of Object.entries(stats))if(report[k]!==v)throw Error("different "+k);
 const sieve=new Uint8Array(50000);sieve.fill(1);sieve[0]=sieve[1]=0;for(let i=2;i*i<sieve.length;i++)if(sieve[i])for(let j=i*i;j<sieve.length;j+=i)sieve[j]=0;
 let CRT=[];for(let it of report.CRT){let u=BigInt(it.u),v=BigInt(it.v),A=it.A.map(a=>a.map(BigInt)),B=it.B.map(a=>a.map(BigInt)),aa=A.map(([x,y])=>[v*x+u*y,v*y-u*x]),bb=B.map(([x,y])=>[v*x-u*y,v*y+u*x]);
 if(gcd(u,v)!==1n||(u+v)%2n===0n||aa.some(([x,y])=>bb.some(([X,Y])=>x===X&&y===Y)))throw Error("bad actual mask");
 let Q=aa.map(([x,y])=>bb.map(([X,Y])=>(x-X)**2n+(y-Y)**2n)),flat=Q.flat(),G=flat.reduce(gcd),K=new Set(flat.map(String)).size,P=1n,covered=0,assigned=0;
 for(let lo of it.starts){let j=0,c=new Set();for(let p=lo;p<2*lo;p++)if(sieve[p]&&p%4===1){let i=Math.floor(j%(it.n**2)/it.n),k=j%it.n;if(Q[i][k]%BigInt(p))throw Error("prime failed");P*=BigInt(p);c.add(i*it.n+k);j++}if(c.size!==it.n**2)throw Error("missing coverage");assigned+=j;covered+=c.size}
 let H=[...aa,...bb].flat().map(x=>x<0n?-x:x).reduce((a,b)=>a>b?a:b);let power=0;while(H*10n<P){H*=10n;power++}
 if(G!==1n||K!==it.K||power!==it.relativeHeightPower||assigned!==it.assigned||covered!==it.pairBlocks)throw Error("CRT discrepancy");
 CRT.push({n:it.n,K,power,assigned,covered,pairs:flat.length});
 }
 return {stats,scopes,CRT};
}
console.log(JSON.stringify(independentReview(JSON.parse(require('fs').readFileSync(process.argv[2],'utf8'))),null,2));
