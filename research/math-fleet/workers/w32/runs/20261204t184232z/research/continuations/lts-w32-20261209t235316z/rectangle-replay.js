const fs=require('fs');
function replay(input){
const check=(x,m)=>{if(!x)throw Error(m)},mod=(a,p)=>(a%p+p)%p,norm=([x,y])=>x*x+y*y,plus=([x,y],[u,v])=>[x+u,y+v],minus=([x,y],[u,v])=>[x-u,y-v],key=a=>a.join(","),positive=([x,y])=>x>0n||x===0n&&y>0n;
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a};
let output=[];
for(const c of input){
 const {k,r}=c,ps=c.lo.concat(c.hi).map(BigInt),q=BigInt(c.q),root=ps.map(p=>{for(let a=1n;a*a<p;a++)for(let b=1n;a*a+b*b<=p;b++)if(a*a+b*b===p){for(let t=0n;t<p;t++)if(mod(a+b*t,p)===0n)return t}throw Error("split")});
 const ev=([x,y],i)=>mod(x+root[i]*y,ps[i]);
 const rows=c.rows.map(t=>t.map(a=>a.map(BigInt))),cols=c.cols.map(t=>t.map(a=>a.map(BigInt)));
 const variants=[["original",rows,cols],["parity_repair",rows.map((t,i)=>i!==k-1?t:t.map((a,j)=>{if(j!==r-1)return a;let v=[a[0]-a[1],a[0]+a[1]];if(!positive(v))v=v.map(x=>-x);return v})),cols]];
 function audit(A,assertGrid){
 const n=A.length,cap=A.reduce((m,a)=>norm(a)>m?norm(a):m,0n);
 check(cap<q&&new Set(A.map(key)).size===n&&A.every(positive),"valid");
 let D=new Set(),V=new Set(),lab=new Map(),local=new Set(),g=0n,edges=0,diag=0,off=0,areaTests=0;
 for(let a=0;a<n;a++){let ti=Math.floor(a/(r*r)),i=Math.floor(ti/k),j=ti%k;check(ps.every((p,s)=>(ev(A[a],s)!==0n)===(s===i||s===j+k)),"mask");
 for(let b=0;b<n;b++){let tj=Math.floor(b/(r*r)),u=Math.floor(tj/k),v=tj%k;let z=norm(A[a])+norm(A[b])+2n*(A[a][0]*A[b][0]+A[a][1]*A[b][1]);check(z>0n,"disjoint");g=gcd(g,z);D.add(z);let w=plus(A[a],A[b]);V.add(key(w));let omit=[i,u,k+j,k+v];check(ps.every((p,s)=>omit.includes(s)||ev(w,s)===0n),"coverage");if(!ps.every((p,s)=>(z%p!==0n)===omit.includes(s)))continue;edges++;let pair=[Math.min(ti,tj),Math.max(ti,tj)].join(","),lk=pair+":"+z;if(!lab.has(z))lab.set(z,new Set());lab.get(z).add(pair);if(!local.has(lk)){local.add(lk);if(i===u||j===v)diag++;else off++}
 }}
 if(assertGrid){
 for(let i=0;i<k;i++)for(let u=i+1;u<k;u++)for(let j=0;j<k;j++)for(let v=j+1;v<k;v++)for(let s=0;s<r;s++)for(let t=0;t<r;t++)for(let x=0;x<r;x++)for(let y=0;y<r;y++){
 const at=(i,j,a,b)=>A[(i*k+j)*r*r+a*r+b];
 let a=at(i,j,s,x),b=at(i,v,s,y),c=at(u,j,t,x),d=at(u,v,t,y);check(key(plus(a,d))===key(plus(b,c)),"rectangle");
 let dr=norm(minus(a,c)),dc=norm(minus(a,b));let qr=q/(ps[i]*ps[u]),qc=q/(ps[k+j]*ps[k+v]);check(dr%qr===0n&&dc%qc===0n&&dr>=qr&&dc>=qc&&4n*cap>=dr+dc,"radius");areaTests++;
 }
 }
 check([...lab.values()].every(s=>s.size<=2),"clean type bound");
 const bound=diag+Math.ceil(off/2);if(assertGrid)check(bound===lab.size,"saturation");
 return {n,K:D.size,V:V.size,gcd:g.toString(),clean:lab.size,cleanLocal:local.size,cleanEdges:edges,cleanCross:[...lab.values()].filter(s=>s.size===2).length,bound,cap:cap.toString(),areaTests,pairs:n*n}
 }
 let ctrl=audit(c.control.map(a=>a.map(BigInt)),false);check(ctrl.K===c.base.K&&ctrl.clean===c.base.clean,"control replay");
 for(let [kind,R,C] of variants){let A=[];for(let i=0;i<k;i++)for(let j=0;j<k;j++)for(let a of R[i])for(let b of C[j])A.push(plus(a,b));if(kind==="original")check(A.every((a,i)=>key(a)===key(c.A[i])),"saved points");let result=audit(A,true);if(kind==="original")check(result.K===c.best.K&&result.clean===c.best.clean,"replay");
 output.push({k,r,kind,ctrl,result,A:A.map(a=>a.map(String))})}
}
return output
}
console.log(JSON.stringify(replay(JSON.parse(fs.readFileSync(process.argv[2],'utf8'))),null,2));
