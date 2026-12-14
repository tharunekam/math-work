function replaySeparated(cases){
 const abs=x=>x<0n?-x:x,mod=(x,p)=>(x%p+p)%p,det=(a,b)=>a[0]*b[1]-a[1]*b[0],mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]-a[1]*b[1]],norm=a=>a[0]**2n-a[0]*a[1]+a[1]**2n,gcd=(a,b)=>b?gcd(b,a%b):abs(a);
 function sqrt(x){if(x<2n)return x;let y=1n<<BigInt(Math.ceil(x.toString(2).length/2));while(true){let z=(y+x/y)/2n;if(z>=y)return y;y=z}}
 function floor(a,p){return (a-mod(a,p))/p}const ceil=(a,p)=>-floor(-a,p);
 function inverse(a,p){for(let i=1n;i<p;i++)if(mod(i*a,p)===1n)return i;throw Error("inverse")}
 function crt(vs,ps){let a=0n,M=1n;for(let i=0;i<ps.length;i++){a+=M*mod((vs[i]-a)*inverse(M,ps[i]),ps[i]);M*=ps[i]}return a}
 let total={scopes:0,universe_points:0,exclusive_points:0,complete_edges:0,configs:0,selected_prime_checks:0,divisibility_checks:0,primitive:0,coefficient_visits:0,actual_fiber_pairs:0,actual_fiber_triples:0},rows=[];
 for(let c of cases){
  const ps=c.ps.map(BigInt),P=ps.reduce((a,b)=>a*b,1n),R=BigInt(c.R2),off=c.offsets.map(a=>a.map(BigInt)),roots=ps.map(p=>{let r=[];for(let x=0n;x<p;x++)if(mod(x*x+x+1n,p)===0n)r.push(x);return r});
  const gens=ps.map((p,i)=>roots[i].map(r=>{let T=sqrt(4n*p/3n)+1n;for(let x=-T;x<=T;x++)for(let y=-T;y<=T;y++)if(norm([x,y])===p&&mod(x+r*y,p)===0n)return[x,y];throw Error("generator")}));
  const tags=z=>ps.map((p,i)=>+(mod(z[0]+roots[i][0]*z[1],p)===off[i][0])+2*+(mod(z[0]+roots[i][1]*z[1],p)===off[i][1]));
  const U=new Map(),T=sqrt(4n*R*P/3n);
  for(let w=0;w<2**ps.length;w++){
    const bits=ps.map((_,i)=>(w>>i)&1);
    let a=bits.reduce((z,b,i)=>mul(z,gens[i][b]),[1n,0n]),b=[-a[1],a[0]-a[1]],o=[crt(bits.map((v,i)=>off[i][v]),ps),0n];
    if(det(a,b)!==P||norm(a)!==P)throw Error("ideal");
    const x0=det(o,b),y0=det(a,o);
    for(let i=ceil(-T-x0,P);i<=floor(T-x0,P);i++)for(let j=ceil(-T-y0,P);j<=floor(T-y0,P);j++){
      total.coefficient_visits++;
      let z=[o[0]+i*a[0]+j*b[0],o[1]+i*a[1]+j*b[1]];if(norm(z)>R)continue;
      let ts=tags(z);if(ts.some((t,i)=>!(t&(bits[i]?2:1))))throw Error("signature");
      U.set(String(z),ts);
    }
  }
  let ex=[...U.values()].filter(t=>t.every(x=>x!==3)).length;
  if(U.size!==c.unionCandidates||ex!==c.exclusiveCandidates)throw Error("universe count mismatch");
  total.scopes++;total.universe_points+=U.size;total.exclusive_points+=ex;
  let rr={n:c.n,k:c.k,shifted:c.shifted,scale:c.R2/c.P,universe:U.size,exclusive:ex,variants:[]};
  for(let kind of ["start","control","union","lowOverlap"]){
    const x=c[kind],A=x.A.map(z=>z.map(BigInt)),B=x.B.map(z=>z.map(BigInt)),points=A.concat(B),seen=new Set(points.map(String));
    if(A.length!==c.n||B.length!==c.n||seen.size!==2*c.n||points.some(z=>!U.has(String(z))))throw Error("configuration");
    if((kind==="start"||kind==="control")&&points.some(z=>U.get(String(z)).includes(3)))throw Error("not exclusive");
    let labels=new Set(),dv=ps.map(()=>0),coresA=ps.map((_,i)=>A.filter(z=>U.get(String(z))[i]===3).length),coresB=ps.map((_,i)=>B.filter(z=>U.get(String(z))[i]===3).length),maxR=points.reduce((v,z)=>norm(z)>v?norm(z):v,0n);
    for(let a of A)for(let b of B){
      let d=[a[0]-b[0],a[1]-b[1]],L=norm(d);if(L<=0n)throw Error("zero");
      labels.add(L);total.complete_edges++;
      let at=U.get(String(a)),bt=U.get(String(b)),forced=1n;
      for(let i=0;i<ps.length;i++){let p=ps[i],div=mod(L,p)===0n;dv[i]+=+div;let expected=at[i]===3||bt[i]===3||at[i]===bt[i];if(div!==expected)throw Error("support");forced*=p**BigInt(+(at[i]===3)+ +(bt[i]===3)+ +(at[i]===bt[i]&&at[i]!==3));total.selected_prime_checks++;}
      if(L%forced)throw Error("mandatory");total.divisibility_checks++;
    }
    let palette=[...labels].sort((a,b)=>a<b?-1:a>b?1:0),g=palette.reduce(gcd);
    if(g!==1n||x.primitive!==1||palette.length!==x.K||palette.some((v,i)=>v!==BigInt(x.palette[i]))||dv.some((v,i)=>v!==x.dividing[i]||v===0||v===c.n*c.n)||maxR!==BigInt(x.maxR2)||coresA.some((v,i)=>v!==x.coreA[i])||coresB.some((v,i)=>v!==x.coreB[i]))throw Error("replay");
    for(let pin of A){
      let fs=new Map(),pt=U.get(String(pin));
      for(let b of B){let L=norm([pin[0]-b[0],pin[1]-b[1]]),bt=U.get(String(b)),ws=[0];for(let i=0;i<ps.length;i++){let choices=pt[i]===3?[1,2]:[L%ps[i]===0n?pt[i]:3-pt[i]],next=[];for(let w of ws)for(let v of choices)if(bt[i]&v)next.push(w+((v===2?1:0)<<i));ws=next}for(let w of ws){let key=String(L)+":"+w;if(!fs.has(key))fs.set(key,{L,bs:[]});fs.get(key).bs.push(b)}}
      for(let {L,bs} of fs.values()){let Q=ps.reduce((a,p)=>L%p?a*p:a,1n),J=P*Q,T=P*Q*Q;
        for(let i=0;i<bs.length;i++)for(let j=i+1;j<bs.length;j++){let u=[bs[j][0]-bs[i][0],bs[j][1]-bs[i][1]];if(norm(u)%J)throw Error("pair ideal");total.actual_fiber_pairs++;
          for(let k=j+1;k<bs.length;k++){let v=[bs[k][0]-bs[i][0],bs[k][1]-bs[i][1]],d=abs(det(u,v));if(!d||d%T||d>3n*L||3n*L*d*d!==norm(u)*norm(v)*norm([u[0]-v[0],u[1]-v[1]]))throw Error("triangle");total.actual_fiber_triples++;}
        }
      }
    }
    total.configs++;total.primitive++;rr.variants.push({kind,K:x.K,coreA:coresA,coreB:coresB,primitive:true,all_selected_active:true});
  }
  rows.push(rr);
 }
 return{classification:"RESEARCH_ONLY",total,rows};
}
const fs=require('fs'); console.log(JSON.stringify(replaySeparated(process.argv.slice(2).map(p=>JSON.parse(fs.readFileSync(p,'utf8')))),null,2));
