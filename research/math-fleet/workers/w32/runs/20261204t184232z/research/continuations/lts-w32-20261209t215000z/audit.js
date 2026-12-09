// node audit.js sparse-reflection.json
function audit(o){
 function factors(n){let r=[];for(let p=2;p*p<=n;p++)if(n%p===0){let e=0,m=1;while(n%p===0){n/=p;e++;m*=p;}r.push([p,e,m]);}if(n>1)r.push([n,1,n]);return r;}
 const mod=(a,m)=>(a%m+m)%m;
 const gcd=(a,b)=>{a=Math.abs(a);b=Math.abs(b);while(b)[a,b]=[b,a%b];return a;};
 const sign=(d,p)=>{let [x,y]=d;let inv=1;while(mod(x*inv,p)!==1)inv++;return mod(y*inv,p);};
 let records=[],detTests=0,indexTests=0;
 // Exhaustively count kernels mod lcm in small examples; use prime-power factors to compute exact index.
 let dirs=[];for(let x=1;x<=12;x++)for(let y=-12;y<=12;y++)if(gcd(x,y)===1){let N=x*x+y*y,q=N/gcd(N,2);dirs.push({d:[x,y],q});}
 for(let i=0;i<dirs.length;i++)for(let j=i+1;j<dirs.length;j++){let a=dirs[i],b=dirs[j],det=Math.abs(a.d[0]*b.d[1]-a.d[1]*b.d[0]);if(!det)continue;
 let h=1;for(let [p,e,m] of factors(gcd(a.q,b.q)))if(sign(a.d,p)===sign(b.d,p))h*=m;
 if(det%h)throw Error("same sign det");detTests++;
 let M=a.q*b.q/gcd(a.q,b.q);if(M>200)continue;let K=0;for(let x=0;x<M;x++)for(let y=0;y<M;y++){if((a.d[0]*y-a.d[1]*x)%a.q===0&&(b.d[0]*y-b.d[1]*x)%b.q===0)K++;}
 if(K*(a.q*b.q/h)!==M*M)throw Error("kernel index");indexTests++;}
 for(let item of o.result.filter(x=>x.quota>0)){let L=Number(item.c?o.P:o.L),qs=item.qs.map(Number),ds=item.ds.map(z=>z.map(Number));let pair=[];
 for(let i=0;i<3;i++){let j=(i+1)%3,h=1;for(let [p,e,m] of factors(gcd(qs[i],qs[j])))if(sign(ds[i],p)===sign(ds[j],p))h*=m;
 let Q=qs[i]*qs[j]/h,D=Math.abs(ds[i][0]*ds[j][1]-ds[i][1]*ds[j][0]);if(D%(L*h)||4*Q<L*L*h)throw Error("pair inequality");pair.push({i,j,h,Q,D,lower:L*L*h/4});}
 records.push({c:item.c,pair});}
 return {detTests,indexTests,records};
}
console.log(JSON.stringify(audit(JSON.parse(require('fs').readFileSync(process.argv[2],'utf8'))),null,2));
