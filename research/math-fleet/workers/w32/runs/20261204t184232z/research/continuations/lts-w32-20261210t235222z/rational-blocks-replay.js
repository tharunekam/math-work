const fs=require('node:fs');
function rationalBlockReplay(data){
 const mod=(x,p)=>(x%p+p)%p,abs=x=>x<0n?-x:x,gcd=(x,y)=>y?gcd(y,x%y):abs(x);
 const ok=(c,m)=>{if(!c)throw Error(m)};
 function inverse(x,p){for(let k=1n;k<p;k++)if(mod(x*k,p)===1n)return k;throw Error("inverse")}
 return data.map(row=>{
  const ps=row.P.map(BigInt),Q=BigInt(row.Q),R=BigInt(row.R),S=BigInt(row.S),L=row.L,m=2**ps.length,fs=row.F.map(x=>x.map(BigInt)),as=[],base=[];
  for(let h=0;h<m;h++){
   let a=1n,b=0n,res=0n;
   for(let j=0;j<ps.length;j++){
    let [c,d0]=fs[j],d=h&(1<<j)?-d0:d0,p=ps[j],t=0n;
    for(;t<p;t++)if(mod(c+d*t,p)===0n)break;
    ok(t<p&&mod(t*t+1n,p)===0n,"split root");
    let D=Q/p;res-=t*D*inverse(D,p);[a,b]=[a*c-b*d,a*d+b*c];
   }
   let r=mod(res,Q);ok(a*a+b*b===Q,"axis norm");
   for(let j=1;j<=L;j++){
    let x=r+Q*BigInt(j);
    as.push({h,j,x:a*x-b,y:b*x+a});
    base.push({h,j,x:a*x+b,y:b*x-a});
   }
  }
  function test(construct){
   let bs=base.map(v=>{let c=construct?(v.h&(1<<(ps.length-1))?S:R):1n;return {...v,c,x:v.x*c,y:v.y*c}}),norm=v=>v.x*v.x+v.y*v.y;
   ok(new Set([...as,...bs].map(v=>v.x+","+v.y)).size===2*row.n,"disjoint");
   let pal=new Set(),g=0n,radius=0n,supports=new Set(),localLabels=new Set(),rationalChecks=0,supportChecks=0,secondDiffChecks=0,edges=0,pinMin=Infinity;
   for(const p of [...as,...bs])if(norm(p)>radius)radius=norm(p);
   for(const b of bs){
    ok(b.x%Q===0n&&b.y%Q===0n,"quotient");
    let z=ps.reduce((v,p)=>{rationalChecks++;return b.x/Q%p===0n&&b.y/Q%p===0n?v*p:v},1n);ok(z===b.c,"rational product");
    let rowValues=new Set(),ds=[];
    for(const a of as){
     let raw=norm(a)+norm(b)-2n*(a.x*b.x+a.y*b.y);ok(raw>0n&&raw%Q===0n,"positive normalized label");let d=raw/Q;
     pal.add(d);g=gcd(g,d);rowValues.add(d);edges++;
     let support=ps.reduce((s,p)=>{supportChecks++;return d%p===0n?s*p:s},1n);supports.add(String(support));ok(support%b.c===0n,"support contains rational product");
     if(a.h===b.h){ok(support===b.c,"same axis support");localLabels.add(d)}
     ds.push(d);if(a.j===L){ok(ds[2]-2n*ds[1]+ds[0]===2n*Q*Q,"second difference");secondDiffChecks++;ds=[]}
    }pinMin=Math.min(pinMin,rowValues.size);
   }
   let e=construct?row.constructed:row.control;
   ok(pal.size===e.K&&g===BigInt(e.gcd)&&radius===BigInt(e.R2)&&supports.size===e.supports&&localLabels.size===e.localLabels&&pinMin===e.pinMin,"full readback match");
   if(construct)ok(pal.size===row.n**2,"global all labels distinct");
   return {K:pal.size,gcd:String(g),rawRadiusSquared:String(radius),edges,rationalChecks,supportChecks,secondDiffChecks,pinMin,supports:supports.size,localLabels:localLabels.size};
  }return {Q:row.Q,n:row.n,constructed:test(true),control:test(false)};
 });
}
console.log(JSON.stringify(rationalBlockReplay(JSON.parse(fs.readFileSync(process.argv[2]||'rational-blocks.json','utf8'))),null,2));
