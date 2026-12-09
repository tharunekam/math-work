// Exact integer regression for JitteredSpectralNullAvoidance.md
function verify(){
 const out={rows:0,slopes:0,outcomes:0,tripleWords:0,crossRealizationLabels:0,branchingSites:0,positiveNoise:0,noiseCases:0,roleConvolutions:0,polynomialChecks:0,probabilityChecks:0};
 const fail=(msg)=>{throw Error(msg)};
 const triple=(a)=>{let map=new Map;for(let i=0;i<a.length;i++)for(let j=i;j<a.length;j++)for(let k=j;k<a.length;k++){let z=a[i]+a[j]+a[k],w=i+","+j+","+k;if(map.has(z))return null;map.set(z,w)}return map};
 const greedy=(n)=>{let a=[0];while(a.length<n){let x=a[a.length-1]+1;while(!triple([...a,x]))x++;a.push(x)}return a};
 const add=(a,b)=>a.map((x,i)=>x+b[i]);
 const conv=(a,b)=>{let q=a.length,c=Array(q).fill(0n);for(let i=0;i<q;i++)for(let j=0;j<q;j++)c[(i+j)%q]+=a[i]*b[j];return c};
 const scale=(a,k)=>a.map(x=>x*k);
 const eq=(a,b)=>a.every((x,i)=>x===b[i]);
 const pol=(a,q,m=1)=>{let z=Array(q).fill(0n);for(const x of a)z[(m*x)%q]++;return z};
 const rows=[];for(let n=4;n<=11;n++){let a=greedy(n);rows.push(a,a.map(x=>7*x+13),a.map(x=>29*x+37))}
 for(let a of rows){out.rows++;if(!triple(a))fail("donor");
  for(let k of [0,2,4]){let s=240*(2**k);for(let p=3*s+120;p<=3*s+180;p+=5){out.slopes++;
    let choices=a.map(x=>{let v=p*x,lo=Math.floor(v/s),r=v%s,up=Math.max(0,r+20-s);if(up)out.branchingSites++;return up?[[lo,20-up],[lo+1,up]]:[[lo,20]]});
    let m=a.length,den=20n**BigInt(m),prob=0n,global=new Map,center=0n,meanx=0n,meany=0n;const phases=[[1n,0n],[0n,1n],[-1n,0n],[0n,-1n]];
    for(let c of choices)for(let [v,w] of c){meanx+=BigInt(w)*phases[v%4][0];meany+=BigInt(w)*phases[v%4][1]}
    let qs=[2,3,4,5,7],split=[[],[],[]];for(let i=0;i<m;i++)split[i%3].push(i);
    const expected=qs.map(q=>{let ps=split.map(ids=>{let p0=Array(q).fill(0n);for(let i of ids)for(let [v,w] of choices[i])p0[v%q]+=BigInt(w);return p0});return scale(conv(conv(ps[0],ps[1]),ps[2]),20n**BigInt(m-3))});
    const observed=qs.map(q=>Array(q).fill(0n));
    const recurse=(i,b,w)=>{if(i<m){for(let [v,h] of choices[i])recurse(i+1,[...b,v],w*BigInt(h));return}
      out.outcomes++;prob+=w;for(let j=0;j<m;j++){if(j&&b[j]<=b[j-1])fail("order");if(b[j]*(2**k)>(3*(2**k)+1)*a[j])fail("price")}
      let t=triple(b);if(!t)fail("rounded B3");out.tripleWords+=t.size;for(let [z,label] of t){if(global.has(z)&&global.get(z)!==label)fail("cross jitter collision");global.set(z,label)}
      let x=0n,y=0n;for(let v of b){x+=phases[v%4][0];y+=phases[v%4][1]}x=20n*x-meanx;y=20n*y-meany;center+=w*(x*x+y*y)**3n;
      for(let j=0;j<qs.length;j++){let q=qs[j],ps=split.map(ids=>pol(ids.map(i=>b[i]),q));observed[j]=add(observed[j],scale(conv(conv(ps[0],ps[1]),ps[2]),w));
        let H=pol([...t.keys()],q),S=pol(b,q);if(!eq(scale(H,6n),add(add(conv(conv(S,S),S),scale(conv(S,pol(b,q,2)),3n)),scale(pol(b,q,3),2n))))fail("unordered polynomial");out.polynomialChecks++;
      }
    };recurse(0,[],1n);
    if(prob!==den)fail("probability total");out.probabilityChecks++;out.crossRealizationLabels+=global.size;
    if(center>0n)out.positiveNoise++;if(center>64n*6n**6n*BigInt(m)**3n*den*20n**6n)fail("centered sixth bound");out.noiseCases++;
    for(let j=0;j<qs.length;j++){if(!eq(observed[j],expected[j]))fail("independent role expectation");out.roleConvolutions++}
  }}}
 if(!out.branchingSites||!out.positiveNoise)fail("vacuous jitter");
 return out
}
console.log(JSON.stringify(verify()));
